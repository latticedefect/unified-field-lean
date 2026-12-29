import Vendor.Whole.Dec29.AmplituhedronParity.TwoRows

/-!
# (11.2) is a theorem: the consecutive sequence of the amplituhedron has exactly `k` sign flips

Tom, 2026-12-29: "prove ConsecutiveFlips".

Arkani-Hamed, Thomas and Trnka (arXiv:1704.05069, §11, (11.2)) state that at every point `Y = C · Z` of the `m = 4` amplituhedron the sequence
`⟨Y 1 i i+1 i+2⟩` has exactly `k` sign flips; with it the dual twistors `W` have `k` flips (`amplituhedron_W_flips_k`). `TwoRows.lean` showed
that the paper's own row comparison does not close it: comparing `⟨0 a b b+1⟩` with `⟨0 a b+1 b+2⟩` directly, the coefficient is
`⟨0 b+1 a a+1⟩`, which is not a boundary and changes sign (`row_coefficient_changes_sign`).

**The proof here.** Go from the row `⟨0 a b b+1⟩` to the row `⟨0 a b+1 b+2⟩` through the row `⟨b b+1 b+2 a⟩`, which shares a consecutive pair
with each. Then both comparisons have boundary coefficients:
* `plucker_left`: `⟨0 a b b+1⟩` over `⟨b b+1 b+2 a⟩` has coefficient `⟨0 b b+1 b+2⟩ · ⟨b b+1 a a+1⟩`;
* `plucker_right`: `⟨b b+1 b+2 a⟩` over `⟨0 a b+1 b+2⟩` has coefficient `−⟨0 b b+1 b+2⟩ · ⟨b+1 b+2 a a+1⟩`.
The first factor is one term of the consecutive sequence and the second is a boundary `≥ 0`, so the tree's `two_rows` applies to both
(`rowR_step`, with `step_arith` for the ends: `⟨b b+1 b+2 b+3⟩ > 0`, and the two twisted cyclic boundaries `⟨0 N b b+1⟩`, `⟨0 N b+1 b+2⟩`
of one sign). Write `R_b` for the number of flips of `⟨0 a b b+1⟩`, `a = b+2, …, n−1`. The step says `R_b = R_{b+1} + [the consecutive
sequence flips between its terms b−1 and b]`. So the flips of the consecutive sequence telescope to `R_1 − R_{n−3} = R_1`
(`consecutive_of_twistors`), and `R_1` is the flips of `⟨0 1 2 a⟩`, which is `k` by the tree's `flips_four`.

* **`consecutive_of_twistors`**: for any twistors `z 0, …, z N` in `ℝ⁴`, with boundaries `⟨i i+1 j j+1⟩ ≥ 0`, twisted cyclic boundaries
  `(−1)^k ⟨0 N j j+1⟩ ≥ 0`, every bracket of four different twistors nonzero, and `k` flips of `⟨0 1 2 j⟩`, the sequence `⟨0 j+1 j+2 j+3⟩`
  has `k` flips.
* **`consecutive_generic`**: so at every point `Y = C · Z` of the tree's amplituhedron where every bracket of four different external
  vectors is nonzero, through the frame of `exists_frame` and `bracketFour_eq_br4`, with the tree's `bracket_four_nonneg`,
  `bracket_four_cyclic_nonneg` and `flips_four`.
* **Genericity is dense** (`dense_generic`): each bracket `⟨C·Z p q r t⟩` with `p, q, r, t` different is nonzero at a coordinate matrix
  (`det_ne_zero_of_injective`). Along `s C₀ + D` it is a polynomial in `s` with nonzero constant term (`eventually_det_ne`, from Mathlib's
  `coeff_det_X_add_C_zero`), and it scales as `c^k` (`bracketFour_smulY`). So it is nonzero at `C₀ + s⁻¹ D` for all large `s`.
  `flips_of_mem_closure` passes the count from a dense set to every point where the sequence has no zero.
* **`consecutiveFlips : ConsecutiveFlips`**: (11.2) at every point of the tree's amplituhedron, `C` totally nonnegative of rank `k`, wherever
  none of the terms is zero. **`amplituhedron_W_flips_k'`**: the dual twistors have exactly `k` flips, with no hypothesis left.

**Triviality check.** `consecutive_of_twistors` uses all the boundaries, not only those through `Z₀`. The agent's numerical test found that
those through `Z₀` with the first sequence do not imply (11.2), and here the coefficients `⟨b b+1 a a+1⟩`, `⟨b+1 b+2 a a+1⟩` are boundaries
without `Z₀`. The conclusion `= k` is not built into the hypotheses: only the first sequence's count enters, and the consecutive count comes
out of the telescoping. At `k = 0` it is `consecutiveFlips_zero`; for `k ≥ 1` it is the paper's claim. The identity `R_b − R_{b+1} = [flip]`
was tested on 400 random points before the Lean was written; that test is not part of the proof.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronParity

open Matrix RH.PositiveGeometry RH.GrassmannJoin RH.ArkaniHamedJoin Filter Topology

/-! ## 1. Two row comparisons whose coefficients are boundaries -/

/-- Rows `⟨o A e f⟩` over `⟨e f g A⟩`: the coefficient is `⟨o e f g⟩⟨e f A A'⟩`. -/
theorem plucker_left (o A A' e f g : Fin 4 → ℝ) :
    br4 o A e f * br4 e f g A' - br4 o A' e f * br4 e f g A = br4 o e f g * br4 e f A A' := by
  rw [br4_expand, br4_expand, br4_expand, br4_expand, br4_expand, br4_expand]
  ring

/-- Rows `⟨e f g A⟩` over `⟨o A f g⟩`: the coefficient is `−⟨o e f g⟩⟨f g A A'⟩`. -/
theorem plucker_right (o A A' e f g : Fin 4 → ℝ) :
    br4 e f g A * br4 o A' f g - br4 e f g A' * br4 o A f g = -(br4 o e f g * br4 f g A A') := by
  rw [br4_expand, br4_expand, br4_expand, br4_expand, br4_expand, br4_expand]
  ring

theorem nflips_front (a : ℕ → ℝ) :
    ∀ M, nflips a (M + 1) = (if a 0 * a 1 < 0 then 1 else 0) + nflips (fun i => a (i + 1)) M
  | 0 => by simp [nflips_succ, nflips_zero]
  | M + 1 => by
    have h := nflips_front a M
    have h2 := nflips_succ (fun i => a (i + 1)) M
    beta_reduce at h2
    rw [nflips_succ, h, h2]
    omega

theorem nflips_neg (a : ℕ → ℝ) (K : ℕ) : nflips (fun j => -a j) K = nflips a K := by
  rw [← nflips_mul_const a K (c := -1) (by norm_num)]
  exact nflips_congr fun i _ => by ring

/-- The bookkeeping of the two comparisons. -/
theorem step_arith {FX FU FV : ℕ} {σ X0 U0 V0 XM UM VM : ℝ} (hσ : σ ≠ 0) (hX0 : X0 ≠ 0) (hU0 : 0 < U0) (hV0 : V0 ≠ 0)
    (hUM : UM ≠ 0) (hXV : 0 < XM * VM)
    (hpos : 0 < σ → FX + (if 0 < XM * UM then 1 else 0) = FU + (if 0 < X0 * U0 then 1 else 0) ∧
        FU + (if 0 < UM * -VM then 1 else 0) = FV + (if 0 < U0 * -V0 then 1 else 0))
    (hneg : σ < 0 → FX + (if 0 < XM * -UM then 1 else 0) = FU + (if 0 < X0 * -U0 then 1 else 0) ∧
        FU + (if 0 < UM * VM then 1 else 0) = FV + (if 0 < U0 * V0 then 1 else 0)) :
    (if σ * X0 < 0 then 1 else 0) + FX = FV + (if σ * V0 < 0 then 1 else 0) := by
  rcases hσ.lt_or_gt with hs | hs
  · obtain ⟨h1, h2⟩ := hneg hs
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hXV with ⟨hx, hv⟩ | ⟨hx, hv⟩ <;>
    rcases hX0.lt_or_gt with a | a <;> rcases hV0.lt_or_gt with c | c <;> rcases hUM.lt_or_gt with u | u <;>
    · simp [mul_pos_iff, mul_neg_iff, hx, hv, hs, a, c, u, hU0, not_lt.2 hx.le, not_lt.2 hv.le, not_lt.2 hs.le,
        not_lt.2 a.le, not_lt.2 c.le, not_lt.2 u.le, not_lt.2 hU0.le] at h1 h2 ⊢
      omega
  · obtain ⟨h1, h2⟩ := hpos hs
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hXV with ⟨hx, hv⟩ | ⟨hx, hv⟩ <;>
    rcases hX0.lt_or_gt with a | a <;> rcases hV0.lt_or_gt with c | c <;> rcases hUM.lt_or_gt with u | u <;>
    · simp [mul_pos_iff, mul_neg_iff, hx, hv, hs, a, c, u, hU0, not_lt.2 hx.le, not_lt.2 hv.le, not_lt.2 hs.le,
        not_lt.2 a.le, not_lt.2 c.le, not_lt.2 u.le, not_lt.2 hU0.le] at h1 h2 ⊢
      omega

/-! ## 2. The projected twistors -/

/-- What the count uses of the twistors `z 0, …, z N` seen through `Y`: the boundaries `⟨i i+1 j j+1⟩ ≥ 0`, the boundaries through
`z N, z 0` of the sign `(−1)^k`, and every bracket of four different twistors nonzero. -/
structure Twistors (z : ℕ → Fin 4 → ℝ) (N k : ℕ) : Prop where
  bdry : ∀ i j, i + 1 < j → j + 1 ≤ N → 0 ≤ br4 (z i) (z (i + 1)) (z j) (z (j + 1))
  cyc : ∀ j, 1 ≤ j → j + 2 ≤ N → 0 ≤ (-1 : ℝ) ^ k * br4 (z 0) (z N) (z j) (z (j + 1))
  gen : ∀ p q r t, p ≤ N → q ≤ N → r ≤ N → t ≤ N → p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t →
    br4 (z p) (z q) (z r) (z t) ≠ 0

/-- **One step.** `R_b`, the flips of `⟨0 a b b+1⟩` for `a = b+2, …, N`, exceeds `R_{b+1}` by one exactly when the consecutive sequence
flips from `⟨0 b b+1 b+2⟩` to `⟨0 b+1 b+2 b+3⟩`. Through the row `⟨b b+1 b+2 a⟩`, compared with both, with boundary coefficients. -/
theorem rowR_step {z : ℕ → Fin 4 → ℝ} {k b M : ℕ} (hT : Twistors z (b + 3 + M) k) (hb : 1 ≤ b) :
    nflips (fun i => br4 (z 0) (z (b + 2 + i)) (z b) (z (b + 1))) (M + 1) =
      nflips (fun i => br4 (z 0) (z (b + 3 + i)) (z (b + 1)) (z (b + 2))) M +
        (if br4 (z 0) (z b) (z (b + 1)) (z (b + 2)) * br4 (z 0) (z (b + 1)) (z (b + 2)) (z (b + 3)) < 0 then 1 else 0) := by
  set σ := br4 (z 0) (z b) (z (b + 1)) (z (b + 2)) with hσdef
  let X : ℕ → ℝ := fun i => br4 (z 0) (z (b + 3 + i)) (z b) (z (b + 1))
  let U : ℕ → ℝ := fun i => br4 (z b) (z (b + 1)) (z (b + 2)) (z (b + 3 + i))
  let V : ℕ → ℝ := fun i => br4 (z 0) (z (b + 3 + i)) (z (b + 1)) (z (b + 2))
  -- the front of `R_b`
  have hfront := nflips_front (fun i => br4 (z 0) (z (b + 2 + i)) (z b) (z (b + 1))) M
  have e0 : br4 (z 0) (z (b + 2 + 0)) (z b) (z (b + 1)) = σ := by
    rw [add_zero, hσdef, br4_rot (z 0) (z b) (z (b + 1)) (z (b + 2))]
  have e1 : br4 (z 0) (z (b + 2 + 1)) (z b) (z (b + 1)) = X 0 := rfl
  have eX : nflips (fun i => br4 (z 0) (z (b + 2 + (i + 1))) (z b) (z (b + 1))) M = nflips X M :=
    nflips_congr fun i _ => by simp only [X, show b + 2 + (i + 1) = b + 3 + i by omega]
  rw [hfront, e0, e1, eX]
  -- nonzero terms
  have hX : ∀ j ≤ M, X j ≠ 0 := fun j hj => hT.gen _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hU : ∀ j ≤ M, U j ≠ 0 := fun j hj => hT.gen _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hV : ∀ j ≤ M, V j ≠ 0 := fun j hj => hT.gen _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hσ : σ ≠ 0 := hT.gen _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  -- the coefficients
  have cL : ∀ j < M, X j * U (j + 1) - X (j + 1) * U j = σ * br4 (z b) (z (b + 1)) (z (b + 3 + j)) (z (b + 3 + j + 1)) :=
    fun j _ => plucker_left (z 0) (z (b + 3 + j)) (z (b + 3 + (j + 1))) (z b) (z (b + 1)) (z (b + 2))
  have cR : ∀ j < M, U j * V (j + 1) - U (j + 1) * V j =
      -(σ * br4 (z (b + 1)) (z (b + 2)) (z (b + 3 + j)) (z (b + 3 + j + 1))) :=
    fun j _ => plucker_right (z 0) (z (b + 3 + j)) (z (b + 3 + (j + 1))) (z b) (z (b + 1)) (z (b + 2))
  have bL : ∀ j < M, 0 ≤ br4 (z b) (z (b + 1)) (z (b + 3 + j)) (z (b + 3 + j + 1)) := fun j hj =>
    hT.bdry b (b + 3 + j) (by omega) (by omega)
  have bR : ∀ j < M, 0 ≤ br4 (z (b + 1)) (z (b + 2)) (z (b + 3 + j)) (z (b + 3 + j + 1)) := fun j hj =>
    hT.bdry (b + 1) (b + 3 + j) (by omega) (by omega)
  -- the ends
  have hU0 : 0 < U 0 := lt_of_le_of_ne (hT.bdry b (b + 2) (by omega) (by omega)) (hU 0 (Nat.zero_le _)).symm
  have hXV : 0 < X M * V M := by
    have h1 := hT.cyc b hb (by omega)
    have h2 := hT.cyc (b + 1) (by omega) (by omega)
    have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have h3 : 0 ≤ X M * V M := by
      have := mul_nonneg h1 h2
      calc (0 : ℝ) ≤ _ := this
        _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (X M * V M) := by simp only [X, V]; ring
        _ = X M * V M := by rw [hsq, one_mul]
    exact lt_of_le_of_ne h3 (mul_ne_zero (hX M le_rfl) (hV M le_rfl)).symm
  have eV0 : br4 (z 0) (z (b + 1)) (z (b + 2)) (z (b + 3)) = V 0 := by
    simp only [V, add_zero]
    exact br4_rot (z 0) (z (b + 1)) (z (b + 2)) (z (b + 3))
  rw [eV0]
  have hstep := step_arith (FX := nflips X M) (FU := nflips U M) (FV := nflips V M) hσ (hX 0 (Nat.zero_le _)) hU0
    (hV 0 (Nat.zero_le _)) (hU M le_rfl) hXV
    (fun hs => ⟨two_rows X U M hX hU fun j hj => by rw [cL j hj]; exact mul_nonneg hs.le (bL j hj), by
        have h := two_rows U (fun i => -V i) M hU (fun j hj => neg_ne_zero.2 (hV j hj)) fun j hj => by
          have := cR j hj
          have := bL j hj
          nlinarith [bR j hj]
        rwa [nflips_neg] at h⟩)
    (fun hs => ⟨by
        have h := two_rows X (fun i => -U i) M hX (fun j hj => neg_ne_zero.2 (hU j hj)) fun j hj => by
          have := cL j hj
          nlinarith [bL j hj]
        rwa [nflips_neg] at h,
      two_rows U V M hU hV fun j hj => by rw [cR j hj]; nlinarith [bR j hj]⟩)
  omega

/-- **The consecutive sequence from the twistors.** With the boundaries, the twisted cyclic boundaries and nonzero brackets, if
`⟨0 1 2 j⟩` flips `k` times then so does `⟨0 j+1 j+2 j+3⟩`: the flips telescope through `R_b`. -/
theorem consecutive_of_twistors {z : ℕ → Fin 4 → ℝ} {k K : ℕ} (hT : Twistors z (K + 3) k)
    (hfirst : nflips (fun j => br4 (z 0) (z 1) (z 2) (z (j + 3))) K = k) :
    nflips (fun j => br4 (z 0) (z (j + 1)) (z (j + 2)) (z (j + 3))) K = k := by
  set s : ℕ → ℝ := fun j => br4 (z 0) (z (j + 1)) (z (j + 2)) (z (j + 3)) with hs
  let R : ℕ → ℕ := fun b => nflips (fun i => br4 (z 0) (z (b + 2 + i)) (z b) (z (b + 1))) (K + 1 - b)
  have hstep : ∀ c, c + 1 ≤ K → R (c + 1) = R (c + 2) + if s c * s (c + 1) < 0 then 1 else 0 := by
    intro c hc
    obtain ⟨M, hM⟩ : ∃ M, K = c + 1 + M := ⟨K - (c + 1), by omega⟩
    have hT' : Twistors z (c + 1 + 3 + M) k := by rw [show c + 1 + 3 + M = K + 3 by omega]; exact hT
    have h := rowR_step hT' (by omega : 1 ≤ c + 1)
    show nflips _ (K + 1 - (c + 1)) = nflips _ (K + 1 - (c + 2)) + _
    rw [show K + 1 - (c + 1) = M + 1 by omega, show K + 1 - (c + 2) = M by omega, h]
  have htel : ∀ d, d ≤ K → R (K - d + 1) + nflips s (K - d) = nflips s K + R (K + 1) := by
    intro d
    induction d with
    | zero => intro _; simp only [Nat.sub_zero]; ring
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      rw [show K - d = K - (d + 1) + 1 by omega] at h1
      have h2 := hstep (K - (d + 1)) (by omega)
      have h3 := nflips_succ s (K - (d + 1))
      rw [show K - (d + 1) + 1 + 1 = K - (d + 1) + 2 from rfl] at h1
      omega
  have h0 := htel K le_rfl
  rw [Nat.sub_self, zero_add, nflips_zero, add_zero] at h0
  have hR1 : R 1 = k := by
    rw [← hfirst]
    show nflips _ (K + 1 - 1) = _
    rw [Nat.add_sub_cancel]
    exact nflips_congr fun i _ => by
      rw [show 1 + 2 + i = i + 3 by omega, br4_rot (z 0) (z 1) (z 2) (z (i + 3))]
  have hRK : R (K + 1) = 0 := by
    show nflips _ (K + 1 - (K + 1)) = 0
    rw [Nat.sub_self, nflips_zero]
  rw [hRK, add_zero, hR1] at h0
  exact h0.symm

/-! ## 3. From the amplituhedron to the twistors, at a generic point -/

variable {k : ℕ}

/-- **Generic**: every bracket of four different external vectors through `Y = C · Z` is nonzero. -/
def Generic {K : ℕ} (Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ) (C : Matrix (Fin k) (Fin (K + 4)) ℝ) : Prop :=
  ∀ p q r t : Fin (K + 4), p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t → bracketFour (C * Z) (Z p) (Z q) (Z r) (Z t) ≠ 0

theorem bracketFour_smul_left (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a : ℝ) (z z' w w' : Fin (k + 4) → ℝ) :
    bracketFour Y (a • z) z' w w' = a * bracketFour Y z z' w w' := by
  simpa using bracketFour_smul Y a 1 1 1 z z' w w'

/-- **(11.2) at a generic point.** -/
theorem consecutive_generic {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C) (hg : Generic Z C) :
    nflips (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3))) K = k := by
  obtain ⟨B, hB, hY⟩ := exists_frame hk hZ hC hr
  have hb : ∀ u v w x, bracketFour (C * Z) u v w x = B.det * br4 (proj B u) (proj B v) (proj B w) (proj B x) :=
    fun u v w x => bracketFour_eq_br4 (C * Z) B hB.ne' hY u v w x
  have hrow : ∀ (a : ℕ) (h : a < K + 4), rowN Z a = Z ⟨a, h⟩ := fun a h => rowN_val Z ⟨a, h⟩ rfl
  have hgen : ∀ p q r t, p < K + 4 → q < K + 4 → r < K + 4 → t < K + 4 → p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t →
      bracketFour (C * Z) (rowN Z p) (rowN Z q) (rowN Z r) (rowN Z t) ≠ 0 := by
    intro p q r t hp hq hr' ht h1 h2 h3 h4 h5 h6
    rw [hrow p hp, hrow q hq, hrow r hr', hrow t ht]
    exact hg _ _ _ _ (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h)) (fun h => h3 (congrArg Fin.val h))
      (fun h => h4 (congrArg Fin.val h)) (fun h => h5 (congrArg Fin.val h)) (fun h => h6 (congrArg Fin.val h))
  let z : ℕ → Fin 4 → ℝ := fun a => proj B (rowN Z a)
  have hT : Twistors z (K + 3) k := by
    refine ⟨fun i j hij hj => ?_, fun j hj1 hj2 => ?_, fun p q r t hp hq hr' ht h1 h2 h3 h4 h5 h6 => ?_⟩
    · have h := bracket_four_nonneg hC hZ (i := ⟨i, by omega⟩) (i' := ⟨i + 1, by omega⟩) (j := ⟨j, by omega⟩)
        (j' := ⟨j + 1, by omega⟩) rfl rfl
      rw [← hrow i (by omega), ← hrow (i + 1) (by omega), ← hrow j (by omega), ← hrow (j + 1) (by omega), hb] at h
      exact (mul_nonneg_iff_of_pos_left hB).1 h
    · have h := bracket_four_cyclic_nonneg (n := K + 3) hC hZ (j := ⟨j, by omega⟩) (j' := ⟨j + 1, by omega⟩) rfl
      rw [bracketFour_smul_left] at h
      have e0 : Z 0 = rowN Z 0 := (hrow 0 (by omega)).symm
      have eN : Z (Fin.last (K + 3)) = rowN Z (K + 3) := (hrow (K + 3) (by omega)).symm
      rw [e0, eN, ← hrow j (by omega), ← hrow (j + 1) (by omega), hb] at h
      have h' : 0 ≤ B.det * ((-1 : ℝ) ^ k * br4 (z 0) (z (K + 3)) (z j) (z (j + 1))) := by
        calc (0 : ℝ) ≤ _ := h
          _ = _ := by ring
      exact (mul_nonneg_iff_of_pos_left hB).1 h'
    · intro h0
      have h := hgen p q r t (by omega) (by omega) (by omega) (by omega) h1 h2 h3 h4 h5 h6
      rw [hb] at h
      exact h (by rw [show br4 (proj B (rowN Z p)) _ _ _ = 0 from h0, mul_zero])
  have hfirst : nflips (fun j => br4 (z 0) (z 1) (z 2) (z (j + 3))) K = k := by
    have h := flips_four hk hZ hC hr fun j hj => hgen 0 1 2 (j + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [hb] at h
    rwa [nflips_mul_const (fun j => br4 (z 0) (z 1) (z 2) (z (j + 3))) K hB.ne'] at h
  have h := consecutive_of_twistors hT hfirst
  simp only [hb]
  rwa [nflips_mul_const (fun j => br4 (z 0) (z (j + 1)) (z (j + 2)) (z (j + 3))) K hB.ne']

/-! ## 4. Generic points are dense -/

/-- Rows of positive data at different places have nonzero determinant. -/
theorem det_ne_zero_of_injective {n d : ℕ} {Z : Matrix (Fin n) (Fin d) ℝ} (hZ : PosData Z) {g : Fin d → Fin n}
    (hg : Function.Injective g) : (Z.submatrix g id).det ≠ 0 := by
  classical
  set s : Finset (Fin n) := Finset.univ.image g with hs
  have hcard : s.card = d := by rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ i, g i ∈ s := fun i => Finset.mem_image_of_mem g (Finset.mem_univ i)
  let σf : Fin d → Fin d := fun i => (s.orderIsoOfFin hcard).symm ⟨g i, hmem i⟩
  have hσ : ∀ i, s.orderEmbOfFin hcard (σf i) = g i := fun i => by
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [σf]
  have hinj : Function.Injective σf := fun i j hij => hg (by rw [← hσ i, ← hσ j, hij])
  let σ : Equiv.Perm (Fin d) := Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hinj)
  have e : Z.submatrix g id = (Z.submatrix (s.orderEmbOfFin hcard) id).submatrix σ id := by
    ext i j
    simp [σ, hσ]
  rw [e, Matrix.det_permute]
  refine mul_ne_zero ?_ (hZ _ (s.orderEmbOfFin hcard).strictMono).ne'
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem addRow_submatrix {m n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (g : Fin m → Fin n) (a : Fin n) :
    addRow (Z.submatrix g id) (Z a) = Z.submatrix (Fin.snoc (α := fun _ => Fin n) g a) id := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem addRow_linear {m : ℕ} {q : Type*} (s : ℝ) (P Q : Matrix (Fin m) q ℝ) (e : q → ℝ) :
    addRow (s • P + Q) e = s • addRow P 0 + addRow Q e := by
  ext i j
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem bracketFour_smulY (c : ℝ) (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (z z' w w' : Fin (k + 4) → ℝ) :
    bracketFour (c • Y) z z' w w' = c ^ k * bracketFour Y z z' w w' := by
  let D : Fin (k + 1 + 1 + 1 + 1) → ℝ :=
    Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ)
      (Fin.snoc (α := fun _ => ℝ) (fun _ => c) 1) 1) 1) 1
  have e : addRow (addRow (addRow (addRow (c • Y) z) z') w) w' =
      Matrix.of fun i j => D i * addRow (addRow (addRow (addRow Y z) z') w) w' i j := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    · simp [D]
  unfold bracketFour
  rw [e, Matrix.det_mul_column]
  simp [D, Fin.prod_univ_castSucc]

/-- A determinant `det (s A + B)` with `det B ≠ 0` is nonzero for all large `s`. -/
theorem eventually_det_ne {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0) :
    ∀ᶠ s : ℝ in atTop, (s • A + B).det ≠ 0 := by
  set P : Polynomial ℝ := ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C + B.map Polynomial.C).det with hP
  have hP0 : P ≠ 0 := fun h => hB (by rw [← Polynomial.coeff_det_X_add_C_zero A B, ← hP, h, Polynomial.coeff_zero])
  have heval : ∀ s : ℝ, (s • A + B).det = P.eval s := fun s => by
    have h := (Polynomial.evalRingHom s).map_det ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C + B.map Polynomial.C)
    rw [Polynomial.coe_evalRingHom] at h
    rw [hP, h]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  filter_upwards [(Polynomial.finite_setOfPred_isRoot hP0).eventually_cofinite_notMem.filter_mono (Filter.atTop_le_cofinite (α := ℝ))]
    with s hs
  rw [heval]
  exact hs

/-- **A bracket of four different vectors is nonzero near every matrix.** -/
theorem dense_bracket_ne {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z) {p q r t : Fin (K + 4)}
    (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ t) (h4 : q ≠ r) (h5 : q ≠ t) (h6 : r ≠ t) :
    Dense {C : Matrix (Fin k) (Fin (K + 4)) ℝ | bracketFour (C * Z) (Z p) (Z q) (Z r) (Z t) ≠ 0} := by
  classical
  have hcard : k ≤ (Finset.univ \ ({p, q, r, t} : Finset (Fin (K + 4)))).card := by
    have h4' : ({p, q, r, t} : Finset (Fin (K + 4))).card ≤ 4 := Finset.card_le_four
    have := Finset.le_card_sdiff ({p, q, r, t} : Finset (Fin (K + 4))) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
  let I := S.orderEmbOfFin hSc
  have hI : ∀ a, I a ≠ p ∧ I a ≠ q ∧ I a ≠ r ∧ I a ≠ t := fun a => by
    have := (Finset.mem_sdiff.1 (hS (Finset.orderEmbOfFin_mem S hSc a))).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  let D : Matrix (Fin k) (Fin (K + 4)) ℝ := Matrix.of fun i a => if a = I i then 1 else 0
  have hDZ : D * Z = Z.submatrix I id := by
    ext i j
    simp [D, Matrix.mul_apply]
  have hBD : bracketFour (D * Z) (Z p) (Z q) (Z r) (Z t) ≠ 0 := by
    rw [hDZ]
    unfold bracketFour
    rw [addRow_submatrix, addRow_submatrix, addRow_submatrix, addRow_submatrix]
    refine det_ne_zero_of_injective hZ ?_
    refine Fin.snoc_injective_of_injective (Fin.snoc_injective_of_injective (Fin.snoc_injective_of_injective
      (Fin.snoc_injective_of_injective I.injective ?_) ?_) ?_) ?_
    · rintro ⟨a, ha⟩; exact (hI a).1 ha
    · rintro ⟨a, ha⟩
      induction a using Fin.lastCases with
      | last => simp at ha; exact h1 ha
      | cast a => simp at ha; exact (hI a).2.1 ha
    · rintro ⟨a, ha⟩
      induction a using Fin.lastCases with
      | last => simp at ha; exact h4 ha
      | cast a =>
        induction a using Fin.lastCases with
        | last => simp at ha; exact h2 ha
        | cast a => simp at ha; exact (hI a).2.2.1 ha
    · rintro ⟨a, ha⟩
      induction a using Fin.lastCases with
      | last => simp at ha; exact h6 ha
      | cast a =>
        induction a using Fin.lastCases with
        | last => simp at ha; exact h5 ha
        | cast a =>
          induction a using Fin.lastCases with
          | last => simp at ha; exact h3 ha
          | cast a => simp at ha; exact (hI a).2.2.2 ha
  intro C₀
  let A := addRow (addRow (addRow (addRow (C₀ * Z) 0) 0) 0) 0
  let Bm := addRow (addRow (addRow (addRow (D * Z) (Z p)) (Z q)) (Z r)) (Z t)
  have hev := eventually_det_ne A Bm hBD
  have hlin : ∀ s : ℝ, bracketFour ((s • C₀ + D) * Z) (Z p) (Z q) (Z r) (Z t) = (s • A + Bm).det := by
    intro s
    unfold bracketFour
    rw [Matrix.add_mul, Matrix.smul_mul, addRow_linear, addRow_linear, addRow_linear, addRow_linear]
  have htend : Tendsto (fun s : ℝ => C₀ + s⁻¹ • D) atTop (𝓝 C₀) := by
    have := ((tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).smul_const D).const_add C₀
    simpa using this
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [hev, eventually_gt_atTop 0] with s hs hs0
  show bracketFour ((C₀ + s⁻¹ • D) * Z) (Z p) (Z q) (Z r) (Z t) ≠ 0
  have e : C₀ + s⁻¹ • D = s⁻¹ • (s • C₀ + D) := by rw [smul_add, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  rw [e, Matrix.smul_mul, bracketFour_smulY, hlin]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs0.ne')) hs

theorem dense_iInter_of_isOpen_fintype {X ι : Type*} [TopologicalSpace X] [Fintype ι] (f : ι → Set X)
    (ho : ∀ i, IsOpen (f i)) (hd : ∀ i, Dense (f i)) : Dense (⋂ i, f i) := by
  classical
  have key : ∀ s : Finset ι, Dense (⋂ i ∈ s, f i) ∧ IsOpen (⋂ i ∈ s, f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [dense_univ]
    | insert a s ha ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hd a).inter_of_isOpen_left ih.1 (ho a), (ho a).inter ih.2⟩
  simpa using (key Finset.univ).1

theorem continuous_bracketFour {n : ℕ} (Z : Matrix (Fin n) (Fin (k + 4)) ℝ) (u v w x : Fin (k + 4) → ℝ) :
    Continuous fun C : Matrix (Fin k) (Fin n) ℝ => bracketFour (C * Z) u v w x :=
  (continuous_addRow (continuous_addRow (continuous_addRow (continuous_addRow (continuous_id.matrix_mul continuous_const) _) _) _)
    _).matrix_det

/-- **Generic points are dense.** -/
theorem dense_generic {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z) :
    Dense {C : Matrix (Fin k) (Fin (K + 4)) ℝ | Generic Z C} := by
  let S : Fin (K + 4) × Fin (K + 4) × Fin (K + 4) × Fin (K + 4) → Set (Matrix (Fin k) (Fin (K + 4)) ℝ) := fun x =>
    {C | x.1 ≠ x.2.1 → x.1 ≠ x.2.2.1 → x.1 ≠ x.2.2.2 → x.2.1 ≠ x.2.2.1 → x.2.1 ≠ x.2.2.2 → x.2.2.1 ≠ x.2.2.2 →
      bracketFour (C * Z) (Z x.1) (Z x.2.1) (Z x.2.2.1) (Z x.2.2.2) ≠ 0}
  have hS : {C : Matrix (Fin k) (Fin (K + 4)) ℝ | Generic Z C} = ⋂ x, S x := by
    ext C
    simp only [Set.mem_setOf_eq, Set.mem_iInter, S, Prod.forall, Generic]
  rw [hS]
  refine dense_iInter_of_isOpen_fintype S (fun x => ?_) (fun x => ?_)
  · obtain ⟨p, q, r, t⟩ := x
    by_cases hd : p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t
    · have e : S (p, q, r, t) = {C | bracketFour (C * Z) (Z p) (Z q) (Z r) (Z t) ≠ 0} := by
        ext C
        simp only [S, Set.mem_setOf_eq]
        exact ⟨fun h => h hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2, fun h _ _ _ _ _ _ => h⟩
      rw [e]
      exact isOpen_ne_fun (continuous_bracketFour Z _ _ _ _) continuous_const
    · have e : S (p, q, r, t) = Set.univ := by
        ext C
        simp only [S, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro a b c d e f
        exact absurd ⟨a, b, c, d, e, f⟩ hd
      rw [e]
      exact isOpen_univ
  · obtain ⟨p, q, r, t⟩ := x
    by_cases hd : p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t
    · have e : S (p, q, r, t) = {C | bracketFour (C * Z) (Z p) (Z q) (Z r) (Z t) ≠ 0} := by
        ext C
        simp only [S, Set.mem_setOf_eq]
        exact ⟨fun h => h hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2, fun h _ _ _ _ _ _ => h⟩
      rw [e]
      exact dense_bracket_ne hk hZ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
    · have e : S (p, q, r, t) = Set.univ := by
        ext C
        simp only [S, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro a b c d e f
        exact absurd ⟨a, b, c, d, e, f⟩ hd
      rw [e]
      exact dense_univ

theorem isOpen_posMinors {n : ℕ} : IsOpen {C : Matrix (Fin k) (Fin n) ℝ | PosMinors C} := by
  have e : {C : Matrix (Fin k) (Fin n) ℝ | PosMinors C} = ⋂ g : Fin k → Fin n, {C | StrictMono g → 0 < minor C g} := by
    ext C
    simp [PosMinors]
  rw [e]
  refine isOpen_iInter_of_finite fun g => ?_
  by_cases hg : StrictMono g
  · have e' : {C : Matrix (Fin k) (Fin n) ℝ | StrictMono g → 0 < minor C g} = {C | 0 < minor C g} := by
      ext C
      simp [hg]
    rw [e']
    exact isOpen_lt continuous_const ((continuous_id.matrix_submatrix _ _).matrix_det)
  · have e' : {C : Matrix (Fin k) (Fin n) ℝ | StrictMono g → 0 < minor C g} = Set.univ := by
      ext C
      simp [hg]
    rw [e']
    exact isOpen_univ

/-- `flips_of_closure` for any set the matrix is a limit of. -/
theorem flips_of_mem_closure {n K k' : ℕ} {S : Set (Matrix (Fin k) (Fin n) ℝ)} {A : Matrix (Fin k) (Fin n) ℝ → ℕ → ℝ}
    (hA : ∀ j, Continuous fun C => A C j) (hS : ∀ C ∈ S, (∀ j ≤ K, A C j ≠ 0) → nflips (A C) K = k')
    {C : Matrix (Fin k) (Fin n) ℝ} (hC : C ∈ closure S) (hnz : ∀ j ≤ K, A C j ≠ 0) : nflips (A C) K = k' := by
  let U : Set (Matrix (Fin k) (Fin n) ℝ) := ⋂ j ∈ Finset.range (K + 1), {D | 0 < A C j * A D j}
  have hU : IsOpen U := isOpen_biInter_finset fun j _ => isOpen_lt continuous_const (continuous_const.mul (hA j))
  have hCU : C ∈ U := Set.mem_iInter₂.2 fun j hj => mul_self_pos.2 (hnz j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  obtain ⟨D, hDU, hD⟩ := mem_closure_iff.1 hC U hU hCU
  have hs : ∀ j ≤ K, 0 < A C j * A D j := fun j hj => Set.mem_iInter₂.1 hDU j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  rw [← hS D hD fun j hj h => by
    have := hs j hj
    rw [h, mul_zero] at this
    exact lt_irrefl _ this]
  unfold nflips
  refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have hp : 0 < (A C i * A C (i + 1)) * (A D i * A D (i + 1)) := by
    have := mul_pos (hs i (by omega)) (hs (i + 1) (by omega))
    calc (0 : ℝ) < _ := this
      _ = _ := by ring
  constructor
  · intro h
    by_contra hc
    exact absurd hp (not_lt.2 (mul_nonpos_iff.2 (Or.inr ⟨h.le, not_lt.1 hc⟩)))
  · intro h
    by_contra hc
    exact absurd hp (not_lt.2 (mul_nonpos_iff.2 (Or.inl ⟨not_lt.1 hc, h.le⟩)))

/-! ## 5. The theorem -/

/-- **(11.2) is a theorem.** At every point `Y = C · Z` of the tree's amplituhedron (`C` totally nonnegative of rank `k`, `Z` positive),
wherever none of its terms is zero, the sequence `⟨Y Z₀ Z_{j+1} Z_{j+2} Z_{j+3}⟩`, `j = 0, …, n − 4`, changes sign exactly `k` times. -/
theorem consecutiveFlips : ConsecutiveFlips := by
  intro k K Z C hk hZ hC hr hnz
  have hS : C ∈ closure {D : Matrix (Fin k) (Fin (K + 4)) ℝ | PosMinors D ∧ Generic Z D} := by
    have h1 : C ∈ closure {D : Matrix (Fin k) (Fin (K + 4)) ℝ | PosMinors D} := mem_closure_posMinors _ C hC hr rfl
    have h2 : {D : Matrix (Fin k) (Fin (K + 4)) ℝ | PosMinors D} ⊆
        closure ({D | PosMinors D} ∩ {D | Generic Z D}) :=
      (dense_generic hk hZ).open_subset_closure_inter isOpen_posMinors
    exact closure_minimal h2 isClosed_closure h1
  refine flips_of_mem_closure (S := {D | PosMinors D ∧ Generic Z D})
    (A := fun D j => bracketFour (D * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)))
    (fun j => continuous_bracketFour Z _ _ _ _) (fun D hD _ => ?_) hS hnz
  have hT : TNN D := fun g hg => (hD.1 g hg).le
  have hF : FullRank D := ⟨Fin.castLE (by omega), Fin.strictMono_castLE _, hD.1 _ (Fin.strictMono_castLE _)⟩
  exact consecutive_generic hk hZ hT hF hD.2

/-- **The paper's claim, with no hypothesis left**: at every point of the tree's amplituhedron the first sequence of the dual twistors of
the projected data has exactly `k` sign flips. -/
theorem amplituhedron_W_flips_k' {K : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C) {B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ} (hB : 0 < B.det)
    (hY : ∀ i, B (Fin.castAdd 4 i) = (C * Z) i)
    (h1 : bracketFour (C * Z) (rowN Z (K + 2)) (rowN Z (K + 3)) (rowN Z 0) (rowN Z 1) ≠ 0)
    (h2 : bracketFour (C * Z) (rowN Z (K + 3)) (rowN Z 0) (rowN Z 1) (rowN Z 2) ≠ 0)
    (hnz : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)) ≠ 0) :
    nflips (fun i => br4 (twistW (fun a => proj B (rowN Z a)) (K + 4) (K + 3)) (twistW (fun a => proj B (rowN Z a)) (K + 4) 0)
        (twistW (fun a => proj B (rowN Z a)) (K + 4) 1) (twistW (fun a => proj B (rowN Z a)) (K + 4) (i + 2))) K = k :=
  amplituhedron_W_flips_k consecutiveFlips hK hk hZ hC hr hB hY h1 h2 hnz

end RH.AmplituhedronParity

end
