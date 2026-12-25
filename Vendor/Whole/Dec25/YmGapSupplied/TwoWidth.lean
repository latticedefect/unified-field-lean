import Vendor.Whole.Other.V265AtPin
import Vendor.Whole.Dec24.PrimeErrors.PNTError

/-!
# The two-width bounds hold: V265 and V298 of the lattice collaboration supplied by the root

Seth Schultz's lattice collaboration reduces `RiemannHypothesis` to a bound on a two by two determinant of block sums of
`f(n) = Λ(n) − 1` over `[x, wx)`, `w = 2, 4`:
* `DesertTargetAudit.V265.TwoWidthBound` (in the build: `Vendor/Whole/Other/V265AtPin.lean`, with
  `riemannHypothesis_of_twoWidthBound`);
* `DesertTargetAudit.V298.ProjectedTwoWidthBound`, the same after removing the logarithmic moment
  (`intake/raw/lattice_collab/src/research/candidates/v298-projected-reader-r1/ProjectedReader.lean:32`, thirteen theorems assume it).
Both are listed as open. The tree has RH and von Koch's bound from it, and that is enough: **`twoWidthBound`** and
**`projectedTwoWidthBound`** below have no hypothesis, and with Schultz's implication `TwoWidthBound ↔ RiemannHypothesis`
(`rh_iff_twoWidthBound`).

These bounds are RH in another form, so this gives no new proof of RH: it closes the two inputs *from* the root.

Used by name: `RH.PrimeErrors.abs_psi_sub_le` (`|ψ(x) − x| ≤ C x^{½+ε}`, `Vendor/Whole/Dec24/PrimeErrors/PNTError.lean:121`, from
`RH.riemann_hypothesis` through `RH.RankCircuitsRH.psiBound`); for the equivalence `RH.RankCircuitsRH.psiBound_of_rh` and
`RH.VonKoch.exists_log_sq_le_rpow`; V265's block lemmas. Copied verbatim, because V298 is not in the build: the definitions of
V282 and V298 and Schultz's lower bound of the variance (`ProjectedVariance.lean`), in the namespaces `V282`, `V298` here.
New: `abel_antitone` (Abel summation against a decreasing weight), `block_psum_le`, and the two bounds.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace RH.YmGapSupplied

/-! ## The reader of V282 and V298, verbatim -/

namespace V282

/-- V265's `f`, verbatim. -/
def f (n : ℕ) : ℝ := (ArithmeticFunction.vonMangoldt n : ℝ) - 1

/-- V265's block, verbatim. -/
def blk (x w : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊

/-- The kernel `k_I(a) = (h_I − √a H_I)/a` of V278 §0. -/
def kW (x w : ℝ) (a : ℕ) : ℝ := ((∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) - Real.sqrt a * (∑ n ∈ blk x w, (1 : ℝ) / n)) / a

theorem mem_blk (x w : ℝ) (n : ℕ) : n ∈ blk x w ↔ x ≤ n ∧ (n : ℝ) < w * x := by
  simp only [blk, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

lemma pos_of_mem_blk {x w : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ∈ blk x w) : (0 : ℝ) < n :=
  lt_of_lt_of_le hx ((mem_blk x w n).1 hn).1

theorem rpow_neg_half {a : ℝ} (ha : 0 < a) : a ^ (-(1 / 2 : ℝ)) = Real.sqrt a / a := by
  rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, Real.sqrt_div_self', one_div]

/-- `k_I(a) = h_I · (1/a) − H_I · a^{-1/2}` on the block. -/
theorem kW_eq (x w : ℝ) (hx : 0 < x) (a : ℕ) (ha : a ∈ blk x w) :
    kW x w a = (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) * ((1 : ℝ) / a) -
      (∑ n ∈ blk x w, (1 : ℝ) / n) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [kW, rpow_neg_half (pos_of_mem_blk hx ha)]
  ring

/-- **O3.** `Σ_{a ∈ I} k_I(a) = 0`. -/
theorem kW_sum_zero (x w : ℝ) (hx : 0 < x) : ∑ a ∈ blk x w, kW x w a = 0 := by
  rw [Finset.sum_congr rfl (kW_eq x w hx), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

end V282

namespace V298

/-- Ordinary arithmetic mean on the literal half-open block. -/
def logMean (x w : ℝ) : ℝ :=
  (∑ n ∈ V282.blk x w, Real.log n) / (V282.blk x w).card

def ell (x w : ℝ) (n : ℕ) : ℝ := Real.log n - logMean x w

def variance (x w : ℝ) : ℝ := ∑ n ∈ V282.blk x w, (ell x w n)^2

def b (x w : ℝ) : ℝ :=
  (∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n) / variance x w

def ktilde (x w : ℝ) (n : ℕ) : ℝ := V282.kW x w n - b x w * ell x w n

def Dtilde (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ V282.blk x w, ktilde x w n * g n

/-- The literal all-epsilon two-width hypothesis; it is not asserted. -/
def ProjectedTwoWidthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    |Dtilde x 2 V282.f| + |Dtilde x 4 V282.f| ≤ C * x ^ ε

theorem ell_sum_zero (x w : ℝ) : ∑ n ∈ V282.blk x w, ell x w n = 0 := by
  by_cases he : V282.blk x w = ∅
  · simp [he]
  have hc : ((V282.blk x w).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  simp only [ell, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, logMean]
  field_simp
  ring

theorem variance_nonneg (x w : ℝ) : 0 ≤ variance x w :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def leftQuarter (x : ℝ) : Finset ℕ := Ico ⌈x⌉₊ ⌈5 * x / 4⌉₊

def rightQuarter (x : ℝ) : Finset ℕ := Ico ⌈7 * x / 4⌉₊ ⌈2 * x⌉₊

theorem real_Ico_card_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b - a - 1 ≤ ((Ico ⌈a⌉₊ ⌈b⌉₊).card : ℝ) := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono hab)]
  have hl := Nat.le_ceil b
  have hu := Nat.ceil_lt_add_one ha
  linarith

theorem leftQuarter_card {x : ℝ} (hx : 256 ≤ x) :
    x / 8 ≤ ((leftQuarter x).card : ℝ) := by
  have h := real_Ico_card_lower (a := x) (b := 5 * x / 4)
    (by linarith) (by linarith)
  change x / 8 ≤ ((Ico ⌈x⌉₊ ⌈5 * x / 4⌉₊).card : ℝ)
  linarith

theorem rightQuarter_card {x : ℝ} (hx : 256 ≤ x) :
    x / 8 ≤ ((rightQuarter x).card : ℝ) := by
  have h := real_Ico_card_lower (a := 7 * x / 4) (b := 2 * x)
    (by linarith) (by linarith)
  change x / 8 ≤ ((Ico ⌈7 * x / 4⌉₊ ⌈2 * x⌉₊).card : ℝ)
  linarith

theorem mem_leftQuarter (x : ℝ) (n : ℕ) :
    n ∈ leftQuarter x ↔ x ≤ n ∧ (n : ℝ) < 5 * x / 4 := by
  simp only [leftQuarter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

theorem mem_rightQuarter (x : ℝ) (n : ℕ) :
    n ∈ rightQuarter x ↔ 7 * x / 4 ≤ n ∧ (n : ℝ) < 2 * x := by
  simp only [rightQuarter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

theorem leftQuarter_subset {x w : ℝ} (hx : 0 ≤ x) (hw : 2 ≤ w) :
    leftQuarter x ⊆ V282.blk x w := by
  intro n hn
  obtain ⟨hl, hu⟩ := (mem_leftQuarter x n).mp hn
  apply (V282.mem_blk x w n).mpr
  have hwidth := mul_le_mul_of_nonneg_right hw hx
  exact ⟨hl, by linarith⟩

theorem rightQuarter_subset {x w : ℝ} (hx : 0 ≤ x) (hw : 2 ≤ w) :
    rightQuarter x ⊆ V282.blk x w := by
  intro n hn
  obtain ⟨hl, hu⟩ := (mem_rightQuarter x n).mp hn
  apply (V282.mem_blk x w n).mpr
  have hwidth := mul_le_mul_of_nonneg_right hw hx
  exact ⟨by linarith, by linarith⟩

theorem quarter_log_gap {x : ℝ} (hx : 0 < x) :
    Real.log (7 * x / 4) - Real.log (5 * x / 4) = Real.log (7 / 5 : ℝ) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem variance_ge_of_subset {x w : ℝ} (S : Finset ℕ) (hS : S ⊆ V282.blk x w)
    (c : ℝ) (hc : ∀ n ∈ S, c ≤ (ell x w n)^2) :
    (S.card : ℝ) * c ≤ variance x w := by
  calc
    _ = ∑ n ∈ S, c := by simp
    _ ≤ ∑ n ∈ S, (ell x w n)^2 := Finset.sum_le_sum hc
    _ ≤ variance x w := Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun _ _ _ => sq_nonneg _)

/-- The paper's deliberately loose uniform lower bound, at every real parent. -/
theorem variance_lower {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    x * (Real.log (7 / 5 : ℝ))^2 / 256 ≤ variance x w := by
  have hx0 : 0 < x := by linarith
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  let γ : ℝ := Real.log (7 / 5 : ℝ)
  have hγ : 0 < γ := Real.log_pos (by norm_num)
  have hgap := quarter_log_gap hx0
  change Real.log (7 * x / 4) - Real.log (5 * x / 4) = γ at hgap
  have hgoal : x * γ^2 / 32 ≤ variance x w := by
    by_cases hm : logMean x w ≤ (Real.log (5 * x / 4) + Real.log (7 * x / 4)) / 2
    · have he : ∀ n ∈ rightQuarter x, γ^2 / 4 ≤ (ell x w n)^2 := by
        intro n hn
        have hn' := (mem_rightQuarter x n).mp hn
        have hl := Real.log_le_log (by positivity : 0 < 7 * x / 4) hn'.1
        have hd : γ / 2 ≤ ell x w n := by dsimp [ell]; linarith
        have hp : 0 ≤ (ell x w n - γ / 2) * (ell x w n + γ / 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hv := variance_ge_of_subset (rightQuarter x)
        (rightQuarter_subset hx0.le hw2) (γ^2 / 4) he
      have hc := mul_le_mul_of_nonneg_right (rightQuarter_card hx) (sq_nonneg γ)
      nlinarith
    · have he : ∀ n ∈ leftQuarter x, γ^2 / 4 ≤ (ell x w n)^2 := by
        intro n hn
        have hn' := (mem_leftQuarter x n).mp hn
        have hn0 : 0 < (n : ℝ) := hx0.trans_le hn'.1
        have hl := Real.log_le_log hn0 hn'.2.le
        have hd : ell x w n ≤ -γ / 2 := by dsimp [ell]; linarith
        have hp : 0 ≤ (-(ell x w n) - γ / 2) * (-(ell x w n) + γ / 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hv := variance_ge_of_subset (leftQuarter x)
        (leftQuarter_subset hx0.le hw2) (γ^2 / 4) he
      have hc := mul_le_mul_of_nonneg_right (leftQuarter_card hx) (sq_nonneg γ)
      nlinarith
  have hnonneg := mul_nonneg hx0.le (sq_nonneg γ)
  change x * γ^2 / 256 ≤ variance x w
  linarith

end V298

/-! ## Abel summation against a decreasing weight -/

/-- **Abel's inequality on a block**: if `g` is nonnegative and decreasing on `[a, b]` and the partial sums of `f` from `a` are at
most `M`, then `|∑_{a ≤ n < b} g(n) f(n)| ≤ g(a) M`. -/
theorem abel_antitone {g f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) {M : ℝ}
    (hg0 : ∀ n, a ≤ n → n ≤ b → 0 ≤ g n) (hg : ∀ n, a ≤ n → n < b → g (n + 1) ≤ g n)
    (hM : ∀ k, a ≤ k → k ≤ b → |∑ n ∈ Ico a k, f n| ≤ M) :
    |∑ n ∈ Ico a b, g n * f n| ≤ g a * M := by
  have key : ∀ m, a + m ≤ b →
      |∑ n ∈ Ico a (a + m), g n * f n - g (a + m) * ∑ n ∈ Ico a (a + m), f n| ≤ (g a - g (a + m)) * M := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hM (a + m + 1) (by omega) (by omega)
      have h3 := hg (a + m) (by omega) (by omega)
      have e1 : ∑ n ∈ Ico a (a + m + 1), g n * f n = ∑ n ∈ Ico a (a + m), g n * f n + g (a + m) * f (a + m) :=
        Finset.sum_Ico_succ_top (by omega) _
      have e2 : ∑ n ∈ Ico a (a + m + 1), f n = ∑ n ∈ Ico a (a + m), f n + f (a + m) :=
        Finset.sum_Ico_succ_top (by omega) _
      have e3 : ∑ n ∈ Ico a (a + m + 1), g n * f n - g (a + m + 1) * ∑ n ∈ Ico a (a + m + 1), f n
          = (∑ n ∈ Ico a (a + m), g n * f n - g (a + m) * ∑ n ∈ Ico a (a + m), f n)
            + (g (a + m) - g (a + m + 1)) * ∑ n ∈ Ico a (a + m + 1), f n := by
        rw [e1, e2]; ring
      rw [← add_assoc, e3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h3)]
      have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h3)
      linarith
  have h := key (b - a) (by omega)
  rw [Nat.add_sub_cancel' hab] at h
  have h5 := hM b hab le_rfl
  have h6 : |g b * ∑ n ∈ Ico a b, f n| ≤ g b * M := by
    rw [abs_mul, abs_of_nonneg (hg0 b hab le_rfl)]
    exact mul_le_mul_of_nonneg_left h5 (hg0 b hab le_rfl)
  have h7 := abs_add_le (∑ n ∈ Ico a b, g n * f n - g b * ∑ n ∈ Ico a b, f n) (g b * ∑ n ∈ Ico a b, f n)
  rw [sub_add_cancel] at h7
  linarith

/-! ## The partial sums of `Λ − 1` on a block -/

open DesertTargetAudit.V265 (f blk detBlk TwoWidthBound)

/-- `∑_{a < n ≤ k} (Λ(n) − 1) = (ψ(k) − k) − (ψ(a) − a)`. -/
lemma sum_f_Ico (a k : ℕ) (h : a ≤ k) :
    ∑ n ∈ Ico (a + 1) (k + 1), f n = (Chebyshev.psi k - k) - (Chebyshev.psi a - a) := by
  have e : ∀ m : ℕ, Chebyshev.psi (m : ℝ) = ∑ n ∈ Ioc 0 m, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    intro m; rw [Chebyshev.psi, Nat.floor_natCast]
  have hs : Ico (a + 1) (k + 1) = Ioc a k := by ext n; simp only [mem_Ico, mem_Ioc]; omega
  have hc := Finset.sum_Ioc_consecutive (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) (Nat.zero_le a) h
  rw [e, e, hs, ← hc]
  simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub h]
  ring

/-- The form of von Koch's bound used here. -/
def PsiPow : Prop := ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → |Chebyshev.psi x - x| ≤ C * x ^ (1 / 2 + ε)

/-- **Partial sums on a block**: from von Koch's bound, `|∑_{⌈x⌉ ≤ n < k} (Λ(n) − 1)| ≤ K x^{½ + ε}` for `k ≤ ⌈4x⌉`. -/
theorem block_psum_le (hψ : PsiPow) {ε : ℝ} (hε : 0 < ε) : ∃ K X : ℝ, 0 ≤ K ∧ 256 ≤ X ∧ ∀ x : ℝ, X ≤ x →
    ∀ k : ℕ, ⌈x⌉₊ ≤ k → k ≤ ⌈4 * x⌉₊ → |∑ n ∈ Ico ⌈x⌉₊ k, f n| ≤ K * x ^ (1 / 2 + ε) := by
  obtain ⟨C, X0, hC⟩ := hψ ε hε
  refine ⟨2 * max C 0 * 4 ^ (1 / 2 + ε), max (X0 + 1) 256, by positivity, le_max_right _ _, fun x hx k hk hk4 => ?_⟩
  have hx1 : X0 + 1 ≤ x := (le_max_left _ _).trans hx
  have hx256 : 256 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hc1 := Nat.le_ceil x
  have hc2 := Nat.ceil_lt_add_one (show 0 ≤ 4 * x by linarith)
  have hpos : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hx0
  obtain ⟨a, ha⟩ : ∃ a, ⌈x⌉₊ = a + 1 := ⟨⌈x⌉₊ - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have ha' : (a : ℝ) + 1 = ⌈x⌉₊ := by rw [ha]; push_cast; ring
  have hm' : (m : ℝ) + 1 ≤ ⌈4 * x⌉₊ := by rw [hm] at hk4; exact_mod_cast hk4
  have ham : a ≤ m := by omega
  have ham' : (a : ℝ) ≤ m := by exact_mod_cast ham
  have hm4 : (m : ℝ) ≤ 4 * x := by linarith
  have hbd : ∀ y : ℝ, X0 ≤ y → 0 ≤ y → y ≤ 4 * x →
      |Chebyshev.psi y - y| ≤ max C 0 * (4 ^ (1 / 2 + ε) * x ^ (1 / 2 + ε)) := by
    intro y h1 h2 h3
    refine (hC y h1).trans ?_
    rw [← Real.mul_rpow (by norm_num) hx0.le]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow h2 h3 (by positivity)) (Real.rpow_nonneg h2 _)
      (le_max_right _ _)
  have b1 := hbd m (by linarith) (Nat.cast_nonneg _) hm4
  have b2 := hbd a (by linarith) (Nat.cast_nonneg _) (ham'.trans hm4)
  rw [ha, hm, sum_f_Ico a m ham]
  refine (abs_sub _ _).trans ?_
  linarith

/-! ## The block sums -/

/-- What one block gives, at `x ≥ X`, with `s = x^{−½}` and `M` a bound of the partial sums. -/
theorem block_bounds {x w M : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    (hM : ∀ k : ℕ, ⌈x⌉₊ ≤ k → k ≤ ⌈4 * x⌉₊ → |∑ n ∈ Ico ⌈x⌉₊ k, f n| ≤ M) :
    (0 ≤ ∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 * x * x ^ (-(1 / 2 : ℝ))) ∧
    (0 ≤ ∑ n ∈ blk x w, (1 : ℝ) / n) ∧ (∑ n ∈ blk x w, (1 : ℝ) / n ≤ 4) ∧
    |∑ n ∈ blk x w, f n / n| ≤ 1 / x * M ∧
    |∑ n ∈ blk x w, f n * (n : ℝ) ^ (-(1 / 2 : ℝ))| ≤ x ^ (-(1 / 2 : ℝ)) * M ∧
    |∑ n ∈ blk x w, f n| ≤ M ∧
    |∑ n ∈ blk x w, (Real.log (5 * x) - Real.log n) * f n| ≤ 2 * M ∧
    ((blk x w).card : ℝ) ≤ 4 * x := by
  have hx0 : 0 < x := by linarith
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw with rfl | rfl <;> norm_num
  have hab : ⌈x⌉₊ ≤ ⌈w * x⌉₊ := Nat.ceil_mono (by nlinarith)
  have hb4 : ⌈w * x⌉₊ ≤ ⌈4 * x⌉₊ := Nat.ceil_mono (by nlinarith)
  have hxa : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hb5 : (⌈w * x⌉₊ : ℝ) ≤ 5 * x := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * x by linarith)
    have h2 : (⌈w * x⌉₊ : ℝ) ≤ ⌈4 * x⌉₊ := by exact_mod_cast hb4
    linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ le_rfl (hab.trans hb4))
  have hMk : ∀ k, ⌈x⌉₊ ≤ k → k ≤ ⌈w * x⌉₊ → |∑ n ∈ Ico ⌈x⌉₊ k, f n| ≤ M := fun k h1 h2 => hM k h1 (h2.trans hb4)
  have hge : ∀ n : ℕ, ⌈x⌉₊ ≤ n → x ≤ n := fun n hn => hxa.trans (by exact_mod_cast hn)
  have hmem : ∀ n ∈ blk x w, x ≤ (n : ℝ) := fun n hn => ((DesertTargetAudit.V265.mem_blk x w n).1 hn).1
  have hcard : ((blk x w).card : ℝ) ≤ 4 * x := by
    have := DesertTargetAudit.V265.card_blk_le x w hx0.le hw1
    nlinarith
  have hs0 : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hpw : ∀ n : ℕ, x ≤ (n : ℝ) → (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := fun n hn =>
    Real.rpow_le_rpow_of_nonpos hx0 hn (by norm_num)
  refine ⟨Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _, ?_,
    DesertTargetAudit.V265.H_nonneg x w hx0, ?_, ?_, ?_, hMk _ hab le_rfl, ?_, hcard⟩
  · calc ∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ∑ _n ∈ blk x w, x ^ (-(1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun n hn => hpw n (hmem n hn)
      _ = (blk x w).card * x ^ (-(1 / 2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hs0.le
  · refine (DesertTargetAudit.V265.H_le x w hx0 hw1).trans ?_
    rw [div_le_iff₀ hx0]; nlinarith
  · have h := abel_antitone (g := fun n : ℕ => 1 / (n : ℝ)) (f := f) hab (fun n _ _ => by positivity)
      (fun n h1 _ => one_div_le_one_div_of_le (by linarith [hge n h1]) (by push_cast; linarith)) hMk
    have e : ∑ n ∈ blk x w, f n / n = ∑ n ∈ Ico ⌈x⌉₊ ⌈w * x⌉₊, 1 / (n : ℝ) * f n :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx0 hxa) hM0)
  · have h := abel_antitone (g := fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) (f := f) hab
      (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n h1 _ => Real.rpow_le_rpow_of_nonpos (by linarith [hge n h1]) (by push_cast; linarith) (by norm_num)) hMk
    have e : ∑ n ∈ blk x w, f n * (n : ℝ) ^ (-(1 / 2 : ℝ))
        = ∑ n ∈ Ico ⌈x⌉₊ ⌈w * x⌉₊, (n : ℝ) ^ (-(1 / 2 : ℝ)) * f n := Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_right (hpw _ hxa) hM0)
  · have h := abel_antitone (g := fun n : ℕ => Real.log (5 * x) - Real.log n) (f := f) hab
      (fun n h1 h2 => sub_nonneg.mpr (Real.log_le_log (by linarith [hge n h1])
        ((show (n : ℝ) ≤ ⌈w * x⌉₊ by exact_mod_cast h2).trans hb5)))
      (fun n h1 _ => sub_le_sub_left (Real.log_le_log (by linarith [hge n h1]) (by push_cast; linarith)) _) hMk
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hM0)
    have h1 : Real.log x ≤ Real.log ⌈x⌉₊ := Real.log_le_log hx0 hxa
    have h2 : Real.log (5 * x) = Real.log 5 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
    have h3 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    show Real.log (5 * x) - Real.log ⌈x⌉₊ ≤ 2
    linarith

lemma half_pow {x ε : ℝ} (hx : 0 < x) : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 + ε) = x ^ ε := by
  rw [← Real.rpow_add hx]; congr 1; ring

/-- The determinant of one block. -/
theorem detBlk_le {x w M : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    (hM : ∀ k : ℕ, ⌈x⌉₊ ≤ k → k ≤ ⌈4 * x⌉₊ → |∑ n ∈ Ico ⌈x⌉₊ k, f n| ≤ M) :
    |detBlk x w| ≤ 8 * (x ^ (-(1 / 2 : ℝ)) * M) := by
  obtain ⟨h0, h1, H0, H1, S1, Sh, -, -, -⟩ := block_bounds hx hw hM
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  unfold detBlk
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg H0]
  have t1 := mul_le_mul h1 S1 (abs_nonneg _) (by positivity)
  have t2 := mul_le_mul H1 Sh (abs_nonneg _) (by norm_num)
  have e : 4 * x * x ^ (-(1 / 2 : ℝ)) * (1 / x * M) = 4 * (x ^ (-(1 / 2 : ℝ)) * M) := by field_simp
  linarith

/-- **V265's bound from von Koch's.** -/
theorem twoWidthBound_of_psi (hψ : PsiPow) : TwoWidthBound := by
  intro ε hε
  obtain ⟨K, X, hK, hX, hb⟩ := block_psum_le hψ hε
  refine ⟨16 * K, X, fun x hx => ?_⟩
  have hx256 := hX.trans hx
  have h2 := detBlk_le hx256 (Or.inl rfl) (hb x hx)
  have h4 := detBlk_le hx256 (Or.inr rfl) (hb x hx)
  have e : x ^ (-(1 / 2 : ℝ)) * (K * x ^ (1 / 2 + ε)) = K * x ^ ε := by
    rw [← half_pow (ε := ε) (by linarith : 0 < x)]; ring
  rw [e] at h2 h4
  linarith

/-- **V265's `TwoWidthBound` holds.** No hypothesis: von Koch's bound comes from `RH.riemann_hypothesis`. -/
theorem twoWidthBound : TwoWidthBound := twoWidthBound_of_psi RH.PrimeErrors.abs_psi_sub_le

/-- von Koch's bound in the form used here, from `RiemannHypothesis` as a hypothesis. -/
theorem psiPow_of_rh (h : RiemannHypothesis) : PsiPow := by
  intro ε hε
  obtain ⟨C, X₀, hC⟩ := RH.RankCircuitsRH.psiBound_of_rh h
  obtain ⟨X₂, hX₂⟩ := RH.VonKoch.exists_log_sq_le_rpow hε
  refine ⟨|C|, max (max X₀ X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxX₀ : X₀ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxX₂ : X₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  rw [← RH.VonKoch.sqrt_mul_rpow (by linarith : 0 < x)]
  calc |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2 := hC x hxX₀
    _ = C * (Real.sqrt x * Real.log x ^ 2) := by ring
    _ ≤ |C| * (Real.sqrt x * Real.log x ^ 2) := by gcongr; exact le_abs_self C
    _ ≤ |C| * (Real.sqrt x * x ^ ε) := by gcongr; exact hX₂ x hxX₂

/-- **`RiemannHypothesis ↔ TwoWidthBound`**: Schultz's implication and its converse. -/
theorem rh_iff_twoWidthBound : RiemannHypothesis ↔ TwoWidthBound :=
  ⟨fun h => twoWidthBound_of_psi (psiPow_of_rh h), DesertTargetAudit.V265.riemannHypothesis_of_twoWidthBound⟩

/-! ## The projected reader -/

/-- The kernel sum of the reader is the determinant. -/
lemma sum_kW_mul (x w : ℝ) (hx : 0 < x) : ∑ n ∈ V282.blk x w, V282.kW x w n * V282.f n = detBlk x w := by
  have e : ∀ n ∈ V282.blk x w, V282.kW x w n * V282.f n
      = (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (f n / n)
        - (∑ n ∈ blk x w, (1 : ℝ) / n) * (f n * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := V282.pos_of_mem_blk hx hn
    rw [DesertTargetAudit.V265.rpow_neg_half_eq hn0]
    show ((∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) - Real.sqrt n * (∑ n ∈ blk x w, (1 : ℝ) / n)) / n * f n = _
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

/-- **V298's bound from von Koch's.** -/
theorem projectedTwoWidthBound_of_psi (hψ : PsiPow) : V298.ProjectedTwoWidthBound := by
  intro ε hε
  obtain ⟨K, X, hK, hX, hb⟩ := block_psum_le hψ hε
  set v : ℝ := Real.log (7 / 5 : ℝ) ^ 2 / 256 with hv
  have hv0 : 0 < v := by
    have : 0 < Real.log (7 / 5 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have one : ∀ x w : ℝ, X ≤ x → (w = 2 ∨ w = 4) → |V298.Dtilde x w V282.f| ≤ (8 + 256 / v) * (K * x ^ ε) := by
    intro x w hx hw
    have hx256 := hX.trans hx
    have hx0 : 0 < x := by linarith
    set M : ℝ := K * x ^ (1 / 2 + ε) with hMdef
    set s : ℝ := x ^ (-(1 / 2 : ℝ)) with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos hx0 _
    have hsM : s * M = K * x ^ ε := by rw [hMdef, ← half_pow (ε := ε) hx0]; ring
    obtain ⟨h0, h1, H0, H1, -, -, hF, hL, hcard⟩ := block_bounds hx256 hw (hb x hx)
    have hdet := detBlk_le hx256 hw (hb x hx)
    have hM0 : 0 ≤ M := by positivity
    -- the logarithms of a block lie within `log 4 ≤ 2` of each other
    have hlo : ∀ n ∈ V282.blk x w, Real.log x ≤ Real.log n ∧ Real.log n ≤ Real.log x + 2 := by
      intro n hn
      obtain ⟨n1, n2⟩ := (V282.mem_blk x w n).1 hn
      have hw4 : w * x ≤ 4 * x := by rcases hw with rfl | rfl <;> nlinarith
      refine ⟨Real.log_le_log hx0 n1, (Real.log_le_log (by linarith) (n2.le.trans hw4)).trans ?_⟩
      rw [Real.log_mul (by norm_num) hx0.ne']
      have h3 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      linarith
    have hvar := V298.variance_lower hx256 hw
    have hvar' : v * x ≤ V298.variance x w := by rw [hv]; linarith
    have hne : (V282.blk x w).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have : V298.variance x w = 0 := by simp [V298.variance, hcon]
      nlinarith [mul_pos hv0 hx0]
    have hc0 : (0 : ℝ) < (V282.blk x w).card := by exact_mod_cast hne.card_pos
    have hmean : Real.log x ≤ V298.logMean x w ∧ V298.logMean x w ≤ Real.log x + 2 := by
      unfold V298.logMean
      rw [le_div_iff₀ hc0, div_le_iff₀ hc0]
      constructor
      · calc Real.log x * (V282.blk x w).card = ∑ _n ∈ V282.blk x w, Real.log x := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun n hn => (hlo n hn).1
      · calc ∑ n ∈ V282.blk x w, Real.log n ≤ ∑ _n ∈ V282.blk x w, (Real.log x + 2) :=
              Finset.sum_le_sum fun n hn => (hlo n hn).2
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    -- the coefficient `b`
    have hkW : ∀ n ∈ V282.blk x w, |V282.kW x w n| ≤ 8 * s := by
      intro n hn
      have n1 := ((V282.mem_blk x w n).1 hn).1
      have hn0 : (0 : ℝ) < n := by linarith
      have e : V282.kW x w n = (∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) * (1 / n)
          - (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ n ∈ blk x w, (1 : ℝ) / n := by
        rw [DesertTargetAudit.V265.rpow_neg_half_eq hn0]
        show ((∑ n ∈ blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) - Real.sqrt n * (∑ n ∈ blk x w, (1 : ℝ) / n)) / n = _
        ring
      have p1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ s := Real.rpow_le_rpow_of_nonpos hx0 n1 (by norm_num)
      have p0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn0.le _
      have q1 := mul_le_mul h1 (one_div_le_one_div_of_le hx0 n1) (by positivity) (by positivity)
      have q2 := mul_le_mul p1 H1 H0 hs0.le
      have q3 : 4 * x * s * (1 / x) = 4 * s := by field_simp
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg h0 (by positivity)), abs_of_nonneg (mul_nonneg p0 H0)]
      linarith
    have hnum : |∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n| ≤ 64 * (x * s) := by
      have e : ∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n
          = ∑ n ∈ V282.blk x w, V282.kW x w n * (Real.log n - Real.log x) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, V282.kW_sum_zero x w hx0, zero_mul, sub_zero]
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ V282.blk x w, |V282.kW x w n * (Real.log n - Real.log x)|
          ≤ ∑ _n ∈ V282.blk x w, 8 * s * 2 := Finset.sum_le_sum fun n hn => by
            rw [abs_mul]
            refine mul_le_mul (hkW n hn) ?_ (abs_nonneg _) (by positivity)
            rw [abs_of_nonneg (by linarith [(hlo n hn).1])]
            linarith [(hlo n hn).2]
        _ = (V282.blk x w).card * (16 * s) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 4 * x * (16 * s) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    have hbb : |V298.b x w| ≤ 64 * s / v := by
      have hvp : 0 < V298.variance x w := lt_of_lt_of_le (mul_pos hv0 hx0) hvar'
      unfold V298.b
      rw [abs_div, abs_of_pos hvp, div_le_div_iff₀ hvp hv0]
      calc |∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n| * v ≤ 64 * (x * s) * v :=
            mul_le_mul_of_nonneg_right hnum hv0.le
        _ = 64 * s * (v * x) := by ring
        _ ≤ 64 * s * V298.variance x w := mul_le_mul_of_nonneg_left hvar' (by positivity)
    -- the logarithmic moment of `f`
    have hell : |∑ n ∈ V282.blk x w, V298.ell x w n * V282.f n| ≤ 4 * M := by
      have e : ∑ n ∈ V282.blk x w, V298.ell x w n * V282.f n
          = (Real.log (5 * x) - V298.logMean x w) * ∑ n ∈ blk x w, f n
            - ∑ n ∈ blk x w, (Real.log (5 * x) - Real.log n) * f n := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        show (Real.log n - V298.logMean x w) * f n = _
        ring
      have h5 : Real.log (5 * x) = Real.log 5 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      have h6 : Real.log 5 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h7 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have h8 : |Real.log (5 * x) - V298.logMean x w| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hmean.1, hmean.2]
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul h8 hF (abs_nonneg _) (by norm_num)
      linarith
    have eD : V298.Dtilde x w V282.f
        = detBlk x w - V298.b x w * ∑ n ∈ V282.blk x w, V298.ell x w n * V282.f n := by
      rw [← sum_kW_mul x w hx0, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      show (V282.kW x w n - V298.b x w * V298.ell x w n) * V282.f n = _
      ring
    rw [eD, ← hsM]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h9 := mul_le_mul hbb hell (abs_nonneg _) (by positivity)
    have e10 : 64 * s / v * (4 * M) = 256 / v * (s * M) := by ring
    linarith
  refine ⟨2 * ((8 + 256 / v) * K), X, fun x hx => ?_⟩
  have h2 := one x 2 hx (Or.inl rfl)
  have h4 := one x 4 hx (Or.inr rfl)
  linarith

/-- **V298's `ProjectedTwoWidthBound` holds.** No hypothesis. -/
theorem projectedTwoWidthBound : V298.ProjectedTwoWidthBound :=
  projectedTwoWidthBound_of_psi RH.PrimeErrors.abs_psi_sub_le

end RH.YmGapSupplied

#print axioms RH.YmGapSupplied.twoWidthBound
#print axioms RH.YmGapSupplied.rh_iff_twoWidthBound
#print axioms RH.YmGapSupplied.projectedTwoWidthBound
