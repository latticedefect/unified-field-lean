import Vendor.Whole.Dec31.ThesisCh7.Braid
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.2.9: `B₃/Z(B₃) ≅ PSL(2, ℤ)` — the kernel of `B₃ → PSL(2, ℤ)` is the centre

Thesis chapter 7 (September text); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`, item 57 (completing
`Braid.lean`, which has the surjection `toSL2 : B₃ ↠ SL(2, ℤ)`).

## The proof

* **Normal form** (`nf_exists`). With `x = σ₁σ₂σ₁`, `y = σ₁σ₂` and `c = y³ = x²`, central, every braid is
  `cᵏ · y^{e₀} · (x y^{e₁}) ⋯ (x y^{e_m}) · x^{ε}` with `e_i ∈ {1, 2}`, the prefix and the last `x` optional. The set of such
  elements contains `1` and is closed under left multiplication by `x`, `y`, `x⁻¹ = c⁻¹x`, `y⁻¹ = c⁻¹y²`, and `x`, `y`
  generate `B₃` (`σ₁ = y⁻¹x`, `σ₂ = x⁻¹y²`).
* **Ping-pong** (`nontrivial`). The images are `X = [[0, 1], [−1, 0]]`, `Y = [[0, 1], [−1, 1]]`, `c ↦ −1`, and each block
  `x y^e` goes to `−D T_e D`, `D = diag(1, −1)`, `T_true = [[1, 1], [0, 1]]`, `T_false = [[1, 0], [1, 1]]` (`Φ_blocks`). A
  nonempty product of these has nonnegative entries summing to at least 3 (`good_prod`), and none of the twelve matrices
  `±D·adj(A)·adj(B)·D`, `A ∈ {1, Y, Y²}`, `B ∈ {1, X}`, does (`bad_not_good`); so a normal form with a block never maps to
  `±1`, and the five without one are checked directly.
* **Conclusion** (`kernel_iff_centre`): `toSL2 g = ±1` iff `g` is central; and the centre is `{cᵏ}` (`centre_iff`).
-/

namespace RH.ThesisCh7.BraidKernel

open RH.ThesisCh7.Braid

-- The grh-compact port's classical instances (see `ComputableEq`) would block `decide` on matrices; removed here.
attribute [-instance] Classical.propDecidable Classical.decEq

local notation "M2" => Matrix (Fin 2) (Fin 2) ℤ

def a : B3 := PresentedGroup.of 0
def b : B3 := PresentedGroup.of 1
/-- `x = σ₁σ₂σ₁`. -/
def x : B3 := a * b * a
/-- `y = σ₁σ₂`. -/
def y : B3 := a * b
/-- `c = y³`. -/
def c : B3 := y ^ 3

theorem braid_ab : a * b * a = b * a * b := B3_braid

theorem x_sq : x ^ 2 = c := braid_square braid_ab

/-- **`c` is central.** -/
theorem c_central (g : B3) : Commute c g := by
  have ca : Commute c a := (braid_central braid_ab).1
  have cb : Commute c b := (braid_central braid_ab).2
  have hcl : Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → B3)) = ⊤ := PresentedGroup.closure_range_of _
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 2 → B3)) := by rw [hcl]; trivial
  refine Subgroup.closure_induction (p := fun g _ => Commute c g) ?_ (Commute.one_right c)
    (fun u v _ _ hu hv => hu.mul_right hv) (fun u _ hu => hu.inv_right) hg
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ca
  · exact cb

theorem pull (g : B3) (k : ℤ) (Z : B3) : g * (c ^ k * Z) = c ^ k * (g * Z) := by
  rw [← mul_assoc, ((c_central g).zpow_left k).eq.symm, mul_assoc]

theorem y_cube : y ^ 3 = y * y * y := by simp only [pow_succ, pow_zero, one_mul]

theorem hy3 (Z : B3) : y * (y * (y * Z)) = c * Z := by rw [c, y_cube]; simp only [mul_assoc]

theorem hx2 (Z : B3) : x * (x * Z) = c * Z := by rw [← x_sq, sq, mul_assoc]

theorem x_inv : x⁻¹ = c⁻¹ * x := by
  rw [← x_sq, sq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

theorem y_inv : y⁻¹ = c⁻¹ * (y * y) := by
  rw [c, y_cube]; group

/-! ## The normal form -/

/-- `y^e`: `e = true` is `y`, `e = false` is `y²`. -/
def ypow (e : Bool) : B3 := if e then y else y * y

def preVal : Option Bool → B3
  | none => 1
  | some e => ypow e

def blockVal : List Bool → B3
  | [] => 1
  | e :: l => x * ypow e * blockVal l

def postVal (p : Bool) : B3 := if p then x else 1

/-- The normal form `cᵏ · pre · blocks · x^{post}`. -/
def nf (k : ℤ) (pre : Option Bool) (bl : List Bool) (post : Bool) : B3 :=
  c ^ k * (preVal pre * (blockVal bl * postVal post))

/-- The set of elements with a normal form. -/
def NF : Set B3 := {g | ∃ k pre bl post, g = nf k pre bl post}

theorem nf_c_inv (g : B3) (h : g ∈ NF) : c⁻¹ * g ∈ NF := by
  obtain ⟨k, pre, bl, post, rfl⟩ := h
  refine ⟨k - 1, pre, bl, post, ?_⟩
  simp only [nf]
  rw [← mul_assoc, ← _root_.zpow_neg_one, ← _root_.zpow_add, show -1 + k = k - 1 by ring]

theorem nf_y (g : B3) (h : g ∈ NF) : y * g ∈ NF := by
  obtain ⟨k, pre, bl, post, rfl⟩ := h
  rcases pre with _ | e
  · refine ⟨k, some true, bl, post, ?_⟩
    simp only [nf, preVal, ypow, if_true, one_mul]; rw [pull]
  · cases e
    · refine ⟨k + 1, none, bl, post, ?_⟩
      simp only [nf, preVal, ypow, Bool.false_eq_true, if_false, one_mul, mul_assoc]
      rw [pull, hy3, _root_.zpow_add_one, mul_assoc]
    · refine ⟨k, some false, bl, post, ?_⟩
      simp only [nf, preVal, ypow, if_true, Bool.false_eq_true, if_false, mul_assoc]
      rw [pull]

theorem nf_x (g : B3) (h : g ∈ NF) : x * g ∈ NF := by
  obtain ⟨k, pre, bl, post, rfl⟩ := h
  rcases pre with _ | e
  · rcases bl with _ | ⟨e, l⟩
    · cases post
      · refine ⟨k, none, [], true, ?_⟩
        simp only [nf, preVal, blockVal, postVal, Bool.false_eq_true, if_false, if_true, one_mul, mul_one]
        exact ((c_central x).zpow_left k).eq.symm
      · refine ⟨k + 1, none, [], false, ?_⟩
        simp only [nf, preVal, blockVal, postVal, if_true, one_mul, Bool.false_eq_true, if_false, mul_one]
        rw [← mul_one x, pull, mul_one, show x * x = c * 1 by rw [← hx2, mul_one], mul_one,
          _root_.zpow_add_one]
    · refine ⟨k + 1, some e, l, post, ?_⟩
      simp only [nf, preVal, blockVal, one_mul, mul_assoc]
      rw [pull, hx2, _root_.zpow_add_one, mul_assoc]
  · refine ⟨k, none, e :: bl, post, ?_⟩
    simp only [nf, preVal, blockVal, one_mul, mul_assoc]
    rw [pull]

/-- `x` and `y` generate `B₃`. -/
theorem closure_xy : Subgroup.closure ({x, y} : Set B3) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  have hx : x ∈ Subgroup.closure ({x, y} : Set B3) := Subgroup.subset_closure (by simp)
  have hy : y ∈ Subgroup.closure ({x, y} : Set B3) := Subgroup.subset_closure (by simp)
  fin_cases i
  · have : (PresentedGroup.of 0 : B3) = y⁻¹ * x := by simp only [x, y, a, b]; group
    show (PresentedGroup.of 0 : B3) ∈ _
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hy) hx
  · have : (PresentedGroup.of 1 : B3) = x⁻¹ * (y * y) := by simp only [x, y, a, b]; group
    show (PresentedGroup.of 1 : B3) ∈ _
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) (Subgroup.mul_mem _ hy hy)

/-- **Every braid has a normal form.** -/
theorem nf_exists (g : B3) : g ∈ NF := by
  have hg : g ∈ Subgroup.closure ({x, y} : Set B3) := by rw [closure_xy]; trivial
  refine Subgroup.closure_induction_left (p := fun g _ => g ∈ NF)
    ⟨0, none, [], false, by simp [nf, preVal, blockVal, postVal]⟩ ?_ ?_ hg
  · intro u hu v _ hv
    rcases hu with rfl | rfl
    · exact nf_x v hv
    · exact nf_y v hv
  · intro u hu v _ hv
    rcases hu with rfl | rfl
    · rw [x_inv, mul_assoc]; exact nf_c_inv _ (nf_x v hv)
    · rw [y_inv, mul_assoc, mul_assoc]; exact nf_c_inv _ (nf_y _ (nf_y v hv))

/-! ## The images -/

def Xm : M2 := !![0, 1; -1, 0]
def Ym : M2 := !![0, 1; -1, 1]
def Dm : M2 := !![1, 0; 0, -1]
def Tm : M2 := !![1, 1; 0, 1]
def Lm : M2 := !![1, 0; 1, 1]

/-- The image as an integer matrix. -/
def Φ (g : B3) : M2 := ((toSL2 g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : M2)

theorem Φ_mul (g h : B3) : Φ (g * h) = Φ g * Φ h := by simp [Φ]
theorem Φ_one : Φ 1 = 1 := by simp [Φ]
theorem Φ_a : Φ a = !![1, 1; 0, 1] := by simp [Φ, toSL2, tA, a]
theorem Φ_b : Φ b = !![1, 0; -1, 1] := by simp [Φ, toSL2, tB, b]
theorem Φ_x : Φ x = Xm := by rw [x, Φ_mul, Φ_mul, Φ_a, Φ_b]; decide
theorem Φ_y : Φ y = Ym := by rw [y, Φ_mul, Φ_a, Φ_b]; decide
theorem Φ_c : Φ c = -1 := by
  rw [c, y_cube, Φ_mul, Φ_mul, Φ_y]; decide

theorem Φ_ypow (e : Bool) : Φ (ypow e) = if e then Ym else Ym * Ym := by
  cases e <;> simp [ypow, Φ_mul, Φ_y]

/-- `cᵏ ↦ ±1`. -/
theorem Φ_c_zpow (k : ℤ) : Φ (c ^ k) = 1 ∨ Φ (c ^ k) = -1 := by
  have hm : ∀ n : ℕ, Φ (c ^ n) = 1 ∨ Φ (c ^ n) = -1 := by
    intro n; induction n with
    | zero => left; simp [Φ_one]
    | succ n ih =>
      rw [pow_succ, Φ_mul, Φ_c]
      rcases ih with h | h <;> rw [h] <;> simp
  have hinv : ∀ g : B3, Φ g = 1 ∨ Φ g = -1 → Φ g⁻¹ = 1 ∨ Φ g⁻¹ = -1 := by
    intro g hg
    have h1 : Φ g⁻¹ * Φ g = 1 := by rw [← Φ_mul, inv_mul_cancel, Φ_one]
    rcases hg with h | h <;> rw [h] at h1
    · left; simpa using h1
    · right; rw [mul_neg, mul_one, neg_eq_iff_eq_neg] at h1; exact h1
  rcases k with n | n
  · simpa using hm n
  · rw [zpow_negSucc]; exact hinv _ (hm _)

/-- The positive product of `T` (`true`) and `L` (`false`). -/
def prodTL : List Bool → M2
  | [] => 1
  | e :: l => (if e then Tm else Lm) * prodTL l

theorem hD : Dm * Dm = 1 := by decide
theorem hDD (Q : M2) : Dm * (Dm * Q) = Q := by rw [← mul_assoc, hD, one_mul]

/-- **Each block maps to `−D T_e D`**, so the blocks give `(−1)^m D·prodTL·D`. -/
theorem Φ_blocks (bl : List Bool) : Φ (blockVal bl) = (-1 : ℤ) ^ bl.length • (Dm * prodTL bl * Dm) := by
  induction bl with
  | nil => simp only [blockVal, prodTL, Φ_one, List.length_nil, pow_zero, one_smul, mul_one, hD]
  | cons e l ih =>
    have key : Φ (x * ypow e) = -(Dm * (if e then Tm else Lm) * Dm) := by
      rw [Φ_mul, Φ_x, Φ_ypow]; cases e <;> decide
    rw [blockVal, Φ_mul (x * ypow e), key, ih, prodTL]
    rw [List.length_cons, pow_succ, mul_neg_one, neg_smul, Matrix.mul_smul, neg_mul]
    simp only [mul_assoc, hDD, smul_neg]

/-- Nonnegative entries, nonzero rows, entry sum at least 3. -/
def Good (M : M2) : Prop :=
  0 ≤ M 0 0 ∧ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ 0 ≤ M 1 1 ∧ 1 ≤ M 0 0 + M 0 1 ∧ 1 ≤ M 1 0 + M 1 1 ∧
    3 ≤ M 0 0 + M 0 1 + M 1 0 + M 1 1

theorem good_prod (l : List Bool) (hl : l ≠ []) : Good (prodTL l) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons e l ih =>
    by_cases h0 : l = []
    · subst h0; cases e <;> (unfold Good; decide)
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih h0
      cases e <;> simp only [prodTL, Bool.false_eq_true, if_false, if_true, Good, Tm, Lm, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one] <;> simp <;> omega

/-- The twelve matrices a good product would have to be: `±D·adj(A)·adj(B)·D`, `A ∈ {1, Y, Y²}`, `B ∈ {1, X}`. -/
def bad : List M2 :=
  ([1, Ym, Ym * Ym] : List M2).flatMap fun A => ([1, Xm] : List M2).flatMap fun B =>
    [Dm * A.adjugate * B.adjugate * Dm, -(Dm * A.adjugate * B.adjugate * Dm)]

theorem bad_not_good : ∀ M ∈ bad, ¬ Good M := by
  unfold Good; decide

/-- Solving `A·(s•Q)·B = t•1` for `Q` when `det A = det B = 1` and `s² = 1`. -/
theorem solve (A B Q : M2) (s t : ℤ) (hA : A.det = 1) (hB : B.det = 1) (hs : s * s = 1)
    (h : A * (s • Q) * B = t • 1) : Q = (s * t) • (A.adjugate * B.adjugate) := by
  have hAA : A.adjugate * A = 1 := by rw [Matrix.adjugate_mul, hA, one_smul]
  have hBB : B * B.adjugate = 1 := by rw [Matrix.mul_adjugate, hB, one_smul]
  have h2 : s • Q = t • (A.adjugate * B.adjugate) := by
    have := congrArg (fun M => A.adjugate * M * B.adjugate) h
    rw [← mul_assoc, ← mul_assoc, hAA, one_mul, mul_assoc, hBB, mul_one] at this
    rw [this, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  calc Q = (s * s) • Q := by rw [hs, one_smul]
    _ = s • (s • Q) := by rw [smul_smul]
    _ = (s * t) • (A.adjugate * B.adjugate) := by rw [h2, smul_smul]

theorem Φ_det (g : B3) : (Φ g).det = 1 := (toSL2 g).2

/-- **Ping-pong: a normal form with anything but `cᵏ` never maps to `±1`.** -/
theorem nontrivial (pre : Option Bool) (bl : List Bool) (post : Bool) (hne : ¬ (pre = none ∧ bl = [] ∧ post = false))
    (t : ℤ) (ht : t = 1 ∨ t = -1) : Φ (preVal pre * (blockVal bl * postVal post)) ≠ t • 1 := by
  intro h
  rcases bl with _ | ⟨e, l⟩
  · rw [Φ_mul, Φ_mul] at h
    rcases pre with _ | ⟨_ | _⟩ <;> cases post
    all_goals first
      | exact hne ⟨rfl, rfl, rfl⟩
      | (rcases ht with rfl | rfl <;>
          simp only [preVal, blockVal, postVal, Φ_ypow, Φ_one, Φ_x, Bool.false_eq_true, if_false, if_true,
            one_mul, mul_one] at h <;> revert h <;> decide)
  · have hbl : (e :: l) ≠ [] := List.cons_ne_nil e l
    rw [Φ_mul, Φ_mul, Φ_blocks] at h
    obtain ⟨A, hAdef⟩ : ∃ A, A = Φ (preVal pre) := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B, B = Φ (postVal post) := ⟨_, rfl⟩
    rw [← hAdef, ← hBdef] at h
    have hs : ((-1 : ℤ) ^ (e :: l).length) * ((-1 : ℤ) ^ (e :: l).length) = 1 := by
      rw [← mul_pow]; norm_num
    have hQ := solve A B (Dm * prodTL (e :: l) * Dm) _ t (by rw [hAdef]; exact Φ_det _) (by rw [hBdef]; exact Φ_det _)
      hs (by rw [← mul_assoc] at h; exact h)
    have hP : prodTL (e :: l) = ((-1 : ℤ) ^ (e :: l).length * t) • (Dm * A.adjugate * B.adjugate * Dm) := by
      have := congrArg (fun M => Dm * M * Dm) hQ
      rw [show Dm * (Dm * prodTL (e :: l) * Dm) * Dm = prodTL (e :: l) by simp only [mul_assoc, hDD, hD, mul_one]]
        at this
      rw [this, Matrix.mul_smul, Matrix.smul_mul]; simp only [mul_assoc]
    have hA : A ∈ ([1, Ym, Ym * Ym] : List M2) := by
      rcases pre with _ | ⟨_ | _⟩ <;> simp [hAdef, preVal, Φ_ypow, Φ_one]
    have hB : B ∈ ([1, Xm] : List M2) := by
      cases post <;> simp [hBdef, postVal, Φ_x, Φ_one]
    have hsign : (-1 : ℤ) ^ (e :: l).length * t = 1 ∨ (-1 : ℤ) ^ (e :: l).length * t = -1 := by
      rcases neg_one_pow_eq_or ℤ (e :: l).length with h1 | h1 <;> rcases ht with rfl | rfl <;> rw [h1] <;> norm_num
    have hmem : prodTL (e :: l) ∈ bad := by
      simp only [bad, List.mem_flatMap]
      refine ⟨A, hA, B, hB, ?_⟩
      rcases hsign with h1 | h1 <;> rw [hP, h1]
      · rw [one_smul]; exact List.mem_cons_self
      · rw [neg_one_smul]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact bad_not_good _ hmem (good_prod _ hbl)

/-- **The kernel of `B₃ → PSL(2, ℤ)` is the centre**: `toSL2 g = ±1` iff `g` is central. -/
theorem kernel_iff_centre (g : B3) : (Φ g = 1 ∨ Φ g = -1) ↔ g ∈ Subgroup.center B3 := by
  constructor
  · intro hg
    obtain ⟨k, pre, bl, post, rfl⟩ := nf_exists g
    by_cases hne : pre = none ∧ bl = [] ∧ post = false
    · obtain ⟨rfl, rfl, rfl⟩ := hne
      rw [Subgroup.mem_center_iff]; intro h
      simp only [nf, preVal, blockVal, postVal, Bool.false_eq_true, if_false, mul_one]
      exact ((c_central h).zpow_left k).eq.symm
    · exfalso
      rw [nf, Φ_mul] at hg
      rcases Φ_c_zpow k with hc | hc <;> rw [hc] at hg
      · rcases hg with h | h
        · exact nontrivial pre bl post hne 1 (Or.inl rfl) (by rw [one_smul]; simpa using h)
        · exact nontrivial pre bl post hne (-1) (Or.inr rfl) (by rw [neg_one_smul]; simpa using h)
      · rcases hg with h | h
        · exact nontrivial pre bl post hne (-1) (Or.inr rfl) (by
            rw [neg_one_smul]; rw [neg_mul, one_mul, neg_eq_iff_eq_neg] at h; exact h)
        · exact nontrivial pre bl post hne 1 (Or.inl rfl) (by
            rw [one_smul]; rw [neg_mul, one_mul, neg_inj] at h; exact h)
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have h1 : Φ a * Φ g = Φ g * Φ a := by rw [← Φ_mul, ← Φ_mul, hg a]
    have h2 : Φ b * Φ g = Φ g * Φ b := by rw [← Φ_mul, ← Φ_mul, hg b]
    have hdet := Φ_det g
    rw [Φ_a] at h1
    rw [Φ_b] at h2
    set M := Φ g
    have e1 := congrFun (congrFun h1 0) 0
    have e2 := congrFun (congrFun h1 0) 1
    have e3 := congrFun (congrFun h2 0) 0
    have e4 := congrFun (congrFun h2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3 e4
    rw [Matrix.det_fin_two] at hdet
    have hm10 : M 1 0 = 0 := by linarith
    have hm01 : M 0 1 = 0 := by linarith
    have hm11 : M 1 1 = M 0 0 := by linarith
    have hsq : M 0 0 * M 0 0 = 1 := by rw [hm10, hm01, hm11] at hdet; linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hsq with h | h
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [hm10, hm01, hm11, h]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [hm10, hm01, hm11, h]

/-- **The centre is `{cᵏ}`** (`c = (σ₁σ₂)³`). -/
theorem centre_iff (g : B3) : g ∈ Subgroup.center B3 ↔ ∃ k : ℤ, g = c ^ k := by
  constructor
  · intro hg
    obtain ⟨k, pre, bl, post, rfl⟩ := nf_exists g
    have hk := (kernel_iff_centre _).2 hg
    by_cases hne : pre = none ∧ bl = [] ∧ post = false
    · obtain ⟨rfl, rfl, rfl⟩ := hne
      exact ⟨k, by simp [nf, preVal, blockVal, postVal]⟩
    · exfalso
      rw [nf, Φ_mul] at hk
      rcases Φ_c_zpow k with hc | hc <;> rw [hc] at hk <;> rcases hk with h | h
      · exact nontrivial pre bl post hne 1 (Or.inl rfl) (by rw [one_smul]; simpa using h)
      · exact nontrivial pre bl post hne (-1) (Or.inr rfl) (by rw [neg_one_smul]; simpa using h)
      · exact nontrivial pre bl post hne (-1) (Or.inr rfl) (by
          rw [neg_one_smul]; rw [neg_mul, one_mul, neg_eq_iff_eq_neg] at h; exact h)
      · exact nontrivial pre bl post hne 1 (Or.inl rfl) (by
          rw [one_smul]; rw [neg_mul, one_mul, neg_inj] at h; exact h)
  · rintro ⟨k, rfl⟩
    rw [Subgroup.mem_center_iff]; intro h
    exact ((c_central h).zpow_left k).eq.symm

end RH.ThesisCh7.BraidKernel
