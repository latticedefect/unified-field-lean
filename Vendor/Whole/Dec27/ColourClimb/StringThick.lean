import Vendor.Whole.Dec27.ColourClimb.CentreSheets
import Vendor.Whole.Dec27.ColourClimb.StringAbove

/-!
# The string of `SU(N)` on every thickness: its tension does not fall when the slice grows

Tom, 2026-12-27: "go for it make sure you use what we have".

`twist_grows` bounds the string from below on slices of one fixed thickness, because its rate is read off one box. Here the rate comes from the sheets of `(ℤ/L)⁴` (`charged_sheets`), where the volume cancels, so it is the same on every thickness. `N ≥ 3`, `0 < β ≤ 1/2500`, `E = quarkCost N β` the cost of a quark on one link, `T` the full step with every plaquette in.

* `boxDefect_three`: the box of side 3 is pure to `1/80` there. `purity_at`: so every box `n × L³`, `L ≥ 6`, is pure at some `n ≤ L` (`RH.OneBox.Box.whole`, `between`). `cube_le_norm`: `Z(L⁴) ≤ (80/79) ‖T‖^L`: the box is the vacuum's.
* `low_of_share`: a small share of the charged states makes each of them light against the vacuum.
* **`string_cube`**, every side `L ≥ 6`: on the slice `L × L × L` a charged state has at most `2 (1152 β)^L` of the vacuum's eigenvalue. In quark links, `string_cube_cost`: it weighs at least `(E - log (9216 N²)) L - log 2`.
* **`string_thick`**, every thickness `B = 6 · 2^j` and every length `A = 2^(k+1) B`: at most `(80/79) (1280 β)^A`. The string may be as long as one likes on a slice as thick as one likes.
* **`tension_every_thickness`**, `tension_su3`: for every `N ≥ 3` and `ε > 0` there is one `β₀`, so that for `β ≤ β₀`, on all these slices at once, the lightest charged state weighs between `(1 - ε) E A - log (80/79)` and `(1 + ε) E A`. **`tension_every_side`**: the same on the cube of every side `L ≥ 6`, with `log 2`.

**Triviality check.** From below the content is that of `charged_sheets`, deletion and a count of sheets, read as a mass. The count is not sharp; at strong coupling its constant is small against `E`, and that is the only reason why the two sides meet.

**What is not here.** One `β₀` for every `N`: the constant of the count does not know the `1/N²` of a quark link, so `β₀` goes down with `N`. `StringAllN.lean` has one for all `N` and every slice (`tension_all_N`), from the same letter `u` on both sides. Weak coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

-- An import makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open Real MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox RH.CentreFlux RH.ColourOrbits
open RH.ToricCode (sheetBase eps_nonneg eps_le)

variable {N : ℕ} [NeZero N] {β : ℝ}

/-- The full step on the slice `a × b × c`. -/
abbrev stepOp (N : ℕ) (β : ℝ) (a b c : ℕ) : L2 (linkHaar N (Fin a × Fin b × Fin c)) →L[ℝ] L2 (linkHaar N (Fin a × Fin b × Fin c)) :=
  kerOp (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β)

/-! ### The box is the vacuum's -/

/-- Each further step gains at most the norm. -/
theorem boxZ_add_le_norm (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) (j a b c : ℕ) : boxZ N β (t + j) a b c ≤ ‖stepOp N β a b c‖ ^ j * boxZ N β t a b c := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set T := stepOp N β a b c
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (linkHaar N (Fin a × Fin b × Fin c)) (K := siteKernel N (sliceSh a b c) β) (siteKernel_symm _ β)
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h := siteKernel_nonneg (sliceSh a b c) hβ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hle : ∀ i, lam i ≤ ‖T‖ := fun i => by
    have h : ‖T (e i)‖ ≤ ‖T‖ * ‖e i‖ := T.le_opNorm (e i)
    rw [show T (e i) = lam i • e i from he i, norm_smul, e.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hZ : ∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (boxZ N β m a b c) := fun m hm => by
    have : NeZero m := ⟨by omega⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hm
    have h := hs n
    rw [← trZ_eq_cyclic, ← hn, ← boxZ_eq_trZ] at h
    exact h
  refine hasSum_le (fun i => ?_) (hZ (t + j) (by omega)) ((hZ t ht).mul_left (‖T‖ ^ j))
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i) j) (pow_nonneg (hnn i) t)

/-- A box pure to `1/80` is the vacuum's. -/
theorem boxZ_le_of_pure (hβ : 0 ≤ β) {t : ℕ} (ht : 2 ≤ t) {a b c : ℕ} (hp : 1 - 1 / 80 ≤ boxZ N β (2 * t) a b c / boxZ N β t a b c ^ 2) : boxZ N β t a b c ≤ 80 / 79 * ‖stepOp N β a b c‖ ^ t := by
  have hZ := boxZ_pos' (N := N) (β := β) t a b c
  have h5 := boxZ_double_le_norm (N := N) hβ ht a b c
  rw [le_div_iff₀ (by positivity)] at hp
  have h6 : (79 / 80) * boxZ N β t a b c * boxZ N β t a b c ≤ ‖stepOp N β a b c‖ ^ t * boxZ N β t a b c := by nlinarith [sq_nonneg (boxZ N β t a b c)]
  have := le_of_mul_le_mul_right h6 hZ
  linarith

/-- **The box of side 3 is pure to `1/80`** for `β ≤ 1/2500`, every `N ≥ 3`. -/
theorem boxDefect_three (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) : boxDefect N β 3 ≤ 1 / 80 := by
  have hb2 : β ≤ 1 / 2 := by linarith
  have hu := quarkLink_pos hN hβ hb2
  have hu1 := (quarkLink_lt_one hN hβ.le hb2).le
  have hsm := quarkLink_small hN hβ.le hb2
  have : NeZero (2 * 3) := ⟨by norm_num⟩
  have hZ := boxZ_pos' (N := N) (β := β) 3 (2 * 3) (2 * 3) (2 * 3)
  have hlo : exp (-4) ≤ boxZ N β 3 (2 * 3) (2 * 3) (2 * 3) := by
    have h := (siteZ_bounds (N := N) (boxSh 3 (2 * 3) (2 * 3) (2 * 3)) hβ.le).1
    have hc : (Fintype.card (Fin 3 × Fin (2 * 3) × Fin (2 * 3) × Fin (2 * 3)) : ℝ) = 648 := by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
    rw [hc] at h
    exact (exp_le_exp.2 (by linarith)).trans h
  have he : 1 / 81 ≤ exp (-4) := by
    have h1 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    have h2 := pow_le_pow_left₀ (exp_pos 1).le (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) 4
    rw [exp_neg, one_div, h1]
    exact inv_anti₀ (pow_pos (exp_pos 1) 4) (h2.trans (by norm_num))
  refine (RH.ColourOrbits.boxDefect_le hβ.le (one_quark hN hβ.le hb2) hu.le hu1 (by norm_num : 2 ≤ 3)).trans ?_
  rw [div_le_iff₀ hZ]
  have h2 : boxZ N β 2 (2 * 3) (2 * 3) (2 * 3) ≤ 1 := (siteZ_bounds _ hβ.le).2
  have h20 := boxZ_pos' (N := N) (β := β) 2 (2 * 3) (2 * 3) (2 * 3)
  have h3 : top N (2 * 3) β * quarkLink N β ^ 4 ≤ 1 / 30000 := by
    calc _ ≤ 1 * quarkLink N β ^ 4 := mul_le_mul_of_nonneg_right (top_le_one hβ.le) (pow_nonneg hu.le 4)
      _ ≤ quarkLink N β := by rw [one_mul]; exact pow_le_of_le_one hu.le hu1 (by norm_num)
      _ ≤ _ := by linarith
  have h30 : 0 ≤ top N (2 * 3) β * quarkLink N β ^ 4 := mul_nonneg (top_pos β).le (pow_nonneg hu.le 4)
  have h4 : (top N (2 * 3) β * quarkLink N β ^ 4) ^ (3 - 2) * boxZ N β 2 (2 * 3) (2 * 3) (2 * 3) ≤ 1 / 30000 * 1 := by
    rw [show 3 - 2 = 1 from rfl, pow_one]
    exact mul_le_mul h3 h2 h20.le (by norm_num)
  linarith

/-- The purity of the first box, in the shape that the doublings use. -/
theorem pure_three (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) : 1 - 1 / 80 ≤ boxZ N β (2 * 3) (2 * 3) (2 * 3) (2 * 3) / boxZ N β 3 (2 * 3) (2 * 3) (2 * 3) ^ 2 := by
  have h1 := boxDefect_three hN hβ hb
  have h2 := purity_of_defect (N := N) (β := β) (L₀ := 3)
  linarith

/-- The purity at every scale `2^k · 3`. -/
theorem pure_scale (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) (k : ℕ) : 1 - 1 / 80 ≤ boxZ N β (2 * (2 ^ k * 3)) (2 * (2 ^ k * 3)) (2 * (2 ^ k * 3)) (2 * (2 ^ k * 3)) / boxZ N β (2 ^ k * 3) (2 * (2 ^ k * 3)) (2 * (2 ^ k * 3)) (2 * (2 ^ k * 3)) ^ 2 := by
  have h := (box_boxZ N hβ.le).scales (L₀ := 3) (by norm_num) (u := 1 / 80) (by norm_num) le_rfl (pure_three hN hβ hb) k
  rwa [show (80 : ℝ) * (1 / 80) = 1 by norm_num, one_pow, mul_one] at h

/-- **Every box `n × L³`, `L ≥ 6`, is pure at some period `n ≤ L`.** -/
theorem purity_at (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) {L : ℕ} (hL : 6 ≤ L) : ∃ n, 2 ≤ n ∧ n ≤ L ∧ 1 - 1 / 80 ≤ boxZ N β (2 * n) L L L / boxZ N β n L L L ^ 2 := by
  have hq : L / 6 ≠ 0 := (Nat.div_pos hL (by omega)).ne'
  set k := Nat.log 2 (L / 6)
  have l1 : 2 ^ k * 6 ≤ L := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
  have l2 : L < 2 ^ (k + 1) * 6 := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hw := (box_boxZ N hβ.le).whole (M := 2 ^ k * 3) (by omega) (v := 1 / 80) (by norm_num) le_rfl (pure_scale hN hβ hb k)
  refine ⟨2 * (2 ^ k * 3), by omega, by omega, ?_⟩
  refine (box_boxZ N hβ.le).between (2 * (2 ^ k * 3)) (by omega) (by omega) ?_ (by norm_num) (by norm_num) (le_trans (le_of_eq (by norm_num)) hw)
  rw [pow_succ] at l2; omega

/-- **On the cube the box is the vacuum's**: `Z(L⁴) ≤ (80/79) ‖T‖^L`. -/
theorem cube_le_norm (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) {L : ℕ} (hL : 6 ≤ L) : boxZ N β L L L L ≤ 80 / 79 * ‖stepOp N β L L L‖ ^ L := by
  obtain ⟨n, hn2, hnL, hp⟩ := purity_at hN hβ hb hL
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hnL
  have h1 := boxZ_add_le_norm (N := N) hβ.le hn2 j L L L
  have h2 := boxZ_le_of_pure hβ.le hn2 hp
  have h0 : 0 ≤ ‖stepOp N β L L L‖ ^ j := pow_nonneg (norm_nonneg _) _
  calc boxZ N β L L L L = boxZ N β (n + j) L L L := by rw [← hj]
    _ ≤ ‖stepOp N β L L L‖ ^ j * boxZ N β n L L L := h1
    _ ≤ ‖stepOp N β L L L‖ ^ j * (80 / 79 * ‖stepOp N β L L L‖ ^ n) := mul_le_mul_of_nonneg_left h2 h0
    _ = 80 / 79 * ‖stepOp N β L L L‖ ^ (n + j) := by rw [pow_add]; ring
    _ = _ := by rw [← hj]

/-! ### From the share to the mass -/

/-- **A small share of the charged states makes each of them light** against the vacuum. -/
theorem low_of_share (hβ : 0 ≤ β) {t a b c : ℕ} (ht : 2 ≤ t) {s C y : ℝ} (hs0 : 0 ≤ s) (hy : 0 ≤ y) (h1 : share N β t a b c ≤ s) (h2 : boxZ N β t a b c ≤ C * ‖stepOp N β a b c‖ ^ t) (h3 : s * C ≤ y ^ t)
    {f : L2 (linkHaar N (Fin a × Fin b × Fin c))} (hf0 : f ≠ 0) (hp : (boxTwistN N β a b c).proj f = 0) {l : ℝ} (hf : stepOp N β a b c f = l • f) : l ≤ y * ‖stepOp N β a b c‖ := by
  have : NeZero t := ⟨by omega⟩
  have hZ := boxZ_pos' (N := N) (β := β) t a b c
  have h4 : l ^ t ≤ chargedZ N β t a b c := by
    have h := pow_le_charged (boxTwistN N β a b c) (NeZero.pos N) (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) hf0 hp hf ht
    rw [← boxZ_eq_trZ] at h; exact h
  unfold share at h1
  rw [div_le_iff₀ hZ] at h1
  refine le_of_pow_le_pow_left₀ (n := t) (by omega) (mul_nonneg hy (norm_nonneg _)) ?_
  calc l ^ t ≤ s * boxZ N β t a b c := h4.trans h1
    _ ≤ s * (C * ‖stepOp N β a b c‖ ^ t) := mul_le_mul_of_nonneg_left h2 hs0
    _ = s * C * ‖stepOp N β a b c‖ ^ t := by ring
    _ ≤ y ^ t * ‖stepOp N β a b c‖ ^ t := mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg _) _)
    _ = _ := (mul_pow _ _ _).symm

/-- The weight of a sheet's face, `576 (1 - e^{-2β})`, is at most `1152 β`. -/
theorem face_le (β : ℝ) : (sheetBase : ℝ) * (1 - exp (-(2 * β))) ≤ 1152 * β := by
  have h := mul_le_mul_of_nonneg_left (eps_le β) (Nat.cast_nonneg sheetBase : (0 : ℝ) ≤ sheetBase)
  refine h.trans (le_of_eq ?_)
  rw [show (sheetBase : ℝ) = 576 by norm_num [sheetBase]]; ring

/-- The share of the charged states in the box `L⁴`, in the coupling. -/
theorem share_cube (hβ : 0 ≤ β) (hb : β ≤ 1 / 2500) (L : ℕ) [NeZero L] : share N β L L L L ≤ (L : ℝ) ^ 2 * (1152 * β) ^ (L ^ 2) := by
  have h0 : 0 ≤ (sheetBase : ℝ) * (1 - exp (-(2 * β))) := mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ)
  unfold share
  rw [div_le_iff₀ (boxZ_pos' L L L L)]
  refine (charged_sheets hβ ((face_le β).trans (by linarith))).trans (mul_le_mul_of_nonneg_right ?_ (boxZ_pos' L L L L).le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (face_le β) _) (sq_nonneg _)

theorem sq_le_two_pow {L : ℕ} (hL : 6 ≤ L) : (80 / 79 : ℝ) * (L : ℝ) ^ 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    push_cast
    rw [pow_succ (2 : ℝ) n]
    linarith

theorem le_pow_nine {m : ℕ} (hm : 36 ≤ m) : (80 / 79 : ℝ) * m ≤ (10 / 9) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h6 : (36 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [pow_succ (10 / 9 : ℝ) n]
    linarith

/-! ### The string from below, on every thickness -/

/-- **The string on the cube of every side** `L ≥ 6`, for every `N ≥ 3` and `0 < β ≤ 1/2500`: a charged state has at most `2 (1152 β)^L` of the vacuum's eigenvalue. -/
theorem string_cube (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) {L : ℕ} (hL : 6 ≤ L) {f : L2 (linkHaar N (Fin L × Fin L × Fin L))} (hf0 : f ≠ 0) (hp : (boxTwistN N β L L L).proj f = 0) {l : ℝ}
    (hf : stepOp N β L L L f = l • f) : l ≤ 2 * (1152 * β) ^ L * ‖stepOp N β L L L‖ := by
  have : NeZero L := ⟨by omega⟩
  have hx : 0 ≤ 1152 * β := by linarith
  refine low_of_share hβ.le (by omega) (by positivity) (by positivity) (share_cube hβ.le hb L) (cube_le_norm hN hβ hb hL) ?_ hf0 hp hf
  rw [mul_pow (2 : ℝ), ← pow_mul, ← sq]
  have h := mul_le_mul_of_nonneg_right (sq_le_two_pow hL) (pow_nonneg hx (L ^ 2))
  linarith

/-- **The string on every thickness, as long as one likes**: `B = 6 · 2^j`, `A = 2^(k+1) B`. A charged state on `A × B × B` has at most `(80/79) (1280 β)^A` of the vacuum's eigenvalue. -/
theorem string_thick (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) (j k : ℕ) {A B : ℕ} (hB : B = 2 * (2 ^ j * 3)) (hA : A = 2 * (2 ^ k * B)) {f : L2 (linkHaar N (Fin A × Fin B × Fin B))} (hf0 : f ≠ 0)
    (hp : (boxTwistN N β A B B).proj f = 0) {l : ℝ} (hf : stepOp N β A B B f = l • f) : l ≤ 80 / 79 * (1280 * β) ^ A * ‖stepOp N β A B B‖ := by
  have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hB6 : 6 ≤ B := by omega
  have : NeZero B := ⟨by omega⟩
  have hx : 0 ≤ 1152 * β := by linarith
  have hb0 := box_boxZ N hβ.le
  -- the box `B⁴` and its two neighbours are pure
  obtain ⟨d0, d1, -, -⟩ := hb0.scale (M := 2 ^ j * 3) (by omega) (v := 1 / 80) (by norm_num) le_rfl (pure_scale hN hβ hb j)
  rw [← hB] at d0 d1
  have p0 : 1 - 1 / 80 ≤ boxZ N β (2 * B) B B B / boxZ N β B B B B ^ 2 := le_trans (by norm_num) d0
  have p1 : 1 - 1 / 80 ≤ boxZ N β (2 * B) (2 * B) B B / boxZ N β B (2 * B) B B ^ 2 := le_trans (by norm_num) d1
  have hB2 : 2 ≤ B := by omega
  -- its charged share, one side doubled
  set s := (B : ℝ) ^ 2 * (1152 * β) ^ (B ^ 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have s0 := share_nonneg (N := N) hβ.le hB2 B B B
  have s1 : share N β B (2 * B) B B ≤ s ^ 2 / (1 - 1 / 80) := by
    rw [share_swap (by omega) (by omega)]
    exact (charged_double hβ.le hB2 B B B (by norm_num) p0).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ s0 (share_cube hβ.le hb B) 2) (by norm_num))
  -- both sides doubled `k` times
  obtain ⟨hsl, hpur⟩ := charged_slab hβ.le hB2 (v := 1 / 80) (by norm_num) (by norm_num) p1 k
  have ht : 2 ≤ 2 ^ k * B := hB2.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have s10 := share_nonneg (N := N) hβ.le hB2 (2 * B) B B
  have hbase : 80 / 79 * s ≤ (1280 * β) ^ (B ^ 2) := by
    have hm : 36 ≤ B ^ 2 := by nlinarith
    have h1 := le_pow_nine hm
    push_cast at h1
    calc 80 / 79 * s = 80 / 79 * (B : ℝ) ^ 2 * (1152 * β) ^ (B ^ 2) := by rw [hs]; ring
      _ ≤ (10 / 9) ^ (B ^ 2) * (1152 * β) ^ (B ^ 2) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hx _)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  have hshare : share N β (2 ^ k * B) A B B ≤ ((1280 * β) ^ A) ^ (2 ^ k * B) := by
    rw [hA]
    calc _ ≤ _ := hsl
      _ ≤ 1 * (share N β B (2 * B) B B / (1 - 1 / 80)) ^ 4 ^ k := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (div_nonneg s10 (by norm_num)) _)
      _ ≤ (((1280 * β) ^ (B ^ 2)) ^ 2) ^ 4 ^ k := by
          rw [one_mul]
          refine pow_le_pow_left₀ (div_nonneg s10 (by norm_num)) ?_ _
          calc share N β B (2 * B) B B / (1 - 1 / 80) ≤ s ^ 2 / (1 - 1 / 80) / (1 - 1 / 80) := div_le_div_of_nonneg_right s1 (by norm_num)
            _ = (80 / 79 * s) ^ 2 := by rw [show (1 : ℝ) - 1 / 80 = 79 / 80 by norm_num]; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase 2
      _ = _ := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1
          rw [show 4 ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring
  have hZ : boxZ N β (2 ^ k * B) A B B ≤ 80 / 79 * ‖stepOp N β A B B‖ ^ (2 ^ k * B) := by
    rw [hA]; exact boxZ_le_of_pure hβ.le ht (hpur)
  refine low_of_share hβ.le ht (by positivity) (by positivity) hshare hZ ?_ hf0 hp hf
  have h1 : (80 / 79 : ℝ) ≤ (80 / 79) ^ (2 ^ k * B) := le_self_pow₀ (by norm_num) (by omega)
  have h2 : 0 ≤ ((1280 * β) ^ A) ^ (2 ^ k * B) := by positivity
  calc ((1280 * β) ^ A) ^ (2 ^ k * B) * (80 / 79) = 80 / 79 * ((1280 * β) ^ A) ^ (2 ^ k * B) := mul_comm _ _
    _ ≤ (80 / 79) ^ (2 ^ k * B) * ((1280 * β) ^ A) ^ (2 ^ k * B) := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := (mul_pow _ _ _).symm

/-! ### In quark links -/

/-- The coupling in quark links: `β ≤ 8 N² e^{-E}`. -/
theorem beta_le_cost (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) : β ≤ 8 * N ^ 2 * exp (-quarkCost N β) := by
  have h := quarkLink_ge hN hβ.le hb
  have hN0 := N_pos (N := N)
  rw [exp_quarkCost hN hβ hb]
  rwa [div_le_iff₀ (by positivity), mul_comm] at h

/-- The power of the coupling as a weight in quark links. -/
theorem pow_le_cost (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) {c : ℝ} (hc : 0 < c) (n : ℕ) : (c * β) ^ n ≤ exp (-((quarkCost N β - log (8 * c * N ^ 2)) * n)) := by
  have hN0 := N_pos (N := N)
  have h1 : c * β ≤ exp (-(quarkCost N β - log (8 * c * N ^ 2))) := by
    rw [neg_sub, sub_eq_add_neg, exp_add, exp_log (by positivity)]
    calc c * β ≤ c * (8 * N ^ 2 * exp (-quarkCost N β)) := mul_le_mul_of_nonneg_left (beta_le_cost hN hβ hb) hc.le
      _ = _ := by ring
  calc (c * β) ^ n ≤ exp (-(quarkCost N β - log (8 * c * N ^ 2))) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring

/-- **The string on the cube in quark links**: at least `E - log (9216 N²)` for each unit of the side. -/
theorem string_cube_cost (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2500) {L : ℕ} (hL : 6 ≤ L) {f : L2 (linkHaar N (Fin L × Fin L × Fin L))} (hf0 : f ≠ 0) (hp : (boxTwistN N β L L L).proj f = 0) {l : ℝ}
    (hf : stepOp N β L L L f = l • f) : l ≤ 2 * exp (-((quarkCost N β - log (9216 * N ^ 2)) * L)) * ‖stepOp N β L L L‖ := by
  have h := pow_le_cost (N := N) hN hβ (by linarith) (c := 1152) (by norm_num) L
  rw [show (8 : ℝ) * 1152 = 9216 by norm_num] at h
  refine (string_cube hN hβ hb hL hf0 hp hf).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith

/-- The cost of a quark link grows like `log (1/β)`. -/
theorem log_le_cost (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) : -log β ≤ quarkCost N β := by
  have hu := quarkLink_pos hN hβ hb
  have h1 := quarkLink_small hN hβ.le hb
  exact neg_le_neg (log_le_log hu (h1.trans (by linarith)))

/-- At strong coupling, for each `N`, a constant is small against a quark link. -/
theorem const_le_cost (hN : 3 ≤ N) {ε K : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 / 2500 ∧ ∀ β, 0 < β → β ≤ β₀ → K ≤ ε * quarkCost N β ∧ 10 * β ≤ ε * quarkCost N β := by
  refine ⟨min (1 / 2500) (min (ε / 10) (exp (-(K / ε)))), by positivity, min_le_left _ _, fun β hβ hb => ?_⟩
  have b1 : β ≤ 1 / 2500 := hb.trans (min_le_left _ _)
  have b2 : β ≤ ε / 10 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : β ≤ exp (-(K / ε)) := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 := log_le_cost hN hβ (by linarith)
  have h2 : log β ≤ -(K / ε) := by rw [← log_exp (-(K / ε))]; exact log_le_log hβ b3
  have h3 := one_le_cost hN hβ (by linarith)
  constructor
  · have h4 : K / ε ≤ quarkCost N β := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at h4
  · nlinarith

/-- **The tension on every thickness, from both sides.** For every `N ≥ 3` and `ε > 0` there is one `β₀`: for `β ≤ β₀`, on every slice `A × B × B` with `B = 6 · 2^j`, `A = 2^(k+1) B`, there is a charged state that weighs at most `(1 + ε) E A`, and none weighs less than `(1 - ε) E A - log (80/79)`. -/
theorem tension_every_thickness (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∀ (j k A B : ℕ), B = 2 * (2 ^ j * 3) → A = 2 * (2 ^ k * B) →
    (∃ f : L2 (linkHaar N (Fin A × Fin B × Fin B)), f ≠ 0 ∧ (boxTwistN N β A B B).proj f = 0 ∧ ∃ l, exp (-((1 + ε) * quarkCost N β * A)) * ‖stepOp N β A B B‖ ≤ l ∧ stepOp N β A B B f = l • f) ∧
    ∀ f : L2 (linkHaar N (Fin A × Fin B × Fin B)), f ≠ 0 → (boxTwistN N β A B B).proj f = 0 → ∀ l : ℝ, stepOp N β A B B f = l • f → l ≤ 80 / 79 * exp (-((1 - ε) * quarkCost N β * A)) * ‖stepOp N β A B B‖ := by
  obtain ⟨β₀, h0, hb0, h⟩ := const_le_cost (N := N) hN (K := log (10240 * N ^ 2)) hε
  refine ⟨β₀, h0, fun β hβ hb j k A B hB hA => ?_⟩
  obtain ⟨hK, hT⟩ := h β hβ hb
  have b1 : β ≤ 1 / 2500 := hb.trans hb0
  have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hB6 : 6 ≤ B := by omega
  have hA1 : 1 ≤ A := by have := Nat.le_mul_of_pos_left B (Nat.two_pow_pos k); omega
  constructor
  · obtain ⟨f, f0, hp, l, hl, hf⟩ := string_above (N := N) hN hβ (by linarith) hA1 (by omega : 1 ≤ B) (by omega : 1 ≤ B)
    exact ⟨f, f0, hp, l, le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))) (norm_nonneg _)) hl, hf⟩
  · intro f f0 hp l hf
    refine (string_thick hN hβ b1 j k hB hA f0 hp hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (norm_nonneg _))
    have h1 := pow_le_cost (N := N) hN hβ (by linarith) (c := 1280) (by norm_num) A
    rw [show (8 : ℝ) * 1280 = 10240 by norm_num] at h1
    exact h1.trans (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))))

/-- **`SU(3)`**: one `β₀` for every thickness and every length. -/
theorem tension_su3 {ε : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∀ (j k A B : ℕ), B = 2 * (2 ^ j * 3) → A = 2 * (2 ^ k * B) →
    (∃ f : L2 (linkHaar 3 (Fin A × Fin B × Fin B)), f ≠ 0 ∧ (boxTwistN 3 β A B B).proj f = 0 ∧ ∃ l, exp (-((1 + ε) * quarkCost 3 β * A)) * ‖stepOp 3 β A B B‖ ≤ l ∧ stepOp 3 β A B B f = l • f) ∧
    ∀ f : L2 (linkHaar 3 (Fin A × Fin B × Fin B)), f ≠ 0 → (boxTwistN 3 β A B B).proj f = 0 → ∀ l : ℝ, stepOp 3 β A B B f = l • f → l ≤ 80 / 79 * exp (-((1 - ε) * quarkCost 3 β * A)) * ‖stepOp 3 β A B B‖ :=
  tension_every_thickness (N := 3) le_rfl hε

/-- **The tension on the cube of every side** `L ≥ 6`, from both sides, with one `β₀` for each `N ≥ 3` and `ε > 0`. -/
theorem tension_every_side (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∀ L : ℕ, 6 ≤ L →
    (∃ f : L2 (linkHaar N (Fin L × Fin L × Fin L)), f ≠ 0 ∧ (boxTwistN N β L L L).proj f = 0 ∧ ∃ l, exp (-((1 + ε) * quarkCost N β * L)) * ‖stepOp N β L L L‖ ≤ l ∧ stepOp N β L L L f = l • f) ∧
    ∀ f : L2 (linkHaar N (Fin L × Fin L × Fin L)), f ≠ 0 → (boxTwistN N β L L L).proj f = 0 → ∀ l : ℝ, stepOp N β L L L f = l • f → l ≤ 2 * exp (-((1 - ε) * quarkCost N β * L)) * ‖stepOp N β L L L‖ := by
  obtain ⟨β₀, h0, hb0, h⟩ := const_le_cost (N := N) hN (K := log (9216 * N ^ 2)) hε
  refine ⟨β₀, h0, fun β hβ hb L hL => ?_⟩
  obtain ⟨hK, hT⟩ := h β hβ hb
  have b1 : β ≤ 1 / 2500 := hb.trans hb0
  constructor
  · obtain ⟨f, f0, hp, l, hl, hf⟩ := string_above (N := N) hN hβ (by linarith) (by omega : 1 ≤ L) (by omega : 1 ≤ L) (by omega : 1 ≤ L)
    exact ⟨f, f0, hp, l, le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))) (norm_nonneg _)) hl, hf⟩
  · intro f f0 hp l hf
    refine (string_cube_cost hN hβ b1 hL f0 hp hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (norm_nonneg _))
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))

end RH.ColourClimb

end
