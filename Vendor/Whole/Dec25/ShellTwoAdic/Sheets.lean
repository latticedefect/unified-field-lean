import Mathlib
import Vendor.Whole.Dec24.GolayTheta.Shells
import Vendor.Whole.Dec25.ShellTwoAdic.Series

/-!
# The two Leech sheets counted: `#sheetB = 4096 R(n)` and `2 #sheet0 = W(E, O) − E²⁴`

Tom, 2026-12-25: "prove the shell counts 2-adic route too". The lattice half of the lattice route to Kolberg's congruences
(`RH.ShellTwoAdic.Tower`): the two sheets of the tree's Leech lattice, `RH.TwoSheets.golayShell n = #sheet0 + #sheetB`,
are counted by the series of `RH.ShellTwoAdic.Series`.

* **The odd sheet** (§3, `sheetB_ncard`): `x ↦ (S(x), ε_{S(x)} x)`, with `S(x)` the coordinates `≡ 3 (mod 4)`, is a bijection
  of `sheetB` onto `C × {x′ : every x′ᵢ ≡ 1 (mod 4)}` (`signs`, `sheetB_shell_eq`, `signs_injOn`). This is the free action of
  the `2¹²` Golay sign changes, written out; it needs only that the code is doubly even (`RH.TwoSheets.golay_doublyEven`)
  and has 4096 words (`codeOf_ncard`, through `RH.GolayTheta.mem_golayWords_iff` and `RH.LeechLattice.golayLeech_card`). The
  sum condition `Σx ≡ 4 (mod 8)` is automatic on the representatives (`sum_mod8_of_rep`). So
  **`#sheetB(n) = 4096 R(n)`**, `R(n) = coeff_{16n}(P²⁴)` (`repSet_ncard`, by the coordinatewise count `card_vecQ`), and
  **`8 ∣ R(n)`** (`eight_dvd_repSet`, from `RH.ShellTwoAdic.quarter_dvd_eight`).
* **The even sheet at odd `n`** (§4, `sheet0_ncard`): `sheet0` is the Leech half `Λ₀ = {y ∈ constrA golayLeech : 4 ∣ Σy}`
  (`RH.GolayTheta.mem_sheet0_iff`). Changing the sign of one odd coordinate (`flip`, at `pick (redN y)`) swaps `Σ ≡ 0` and
  `Σ ≡ 2 (mod 4)`, and the vectors `2z` all have `Σ ≡ 2 (mod 4)` since `Σz ≡ z·z = n` is odd (`two_mul_leechHalf_shell`).
  So `2 #Λ₀(n) = r_{N(A₁²⁴)}(n) − r_{ℤ²⁴}(n) = coeff_{4n}(W_C(E, O) − E²⁴)` (`RH.PlaneJoins.rA_eq_coeff`,
  `RH.PlaneJoins.card_cosetF`, `wEnum_golay` from `RH.LeechLattice.golayLeech_wcount`), and with
  `RH.ShellTwoAdic.sheet0Series`: **`#sheet0(n) = 759·2⁷·C(n) + 2¹⁵·rest(n)`**.
* **The shell** (§5, `golayShell_sheets`): `golayShell n = 759·2⁷·C(n) + 2¹⁵·rest(n) + 2¹² R(n)` at every odd `n`.
-/

set_option autoImplicit false

namespace RH.ShellTwoAdic

open Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.LeechLattice RH.PlaneJoins
open RH.TwoSheets (sheet0 sheetB codeOf golayWords golayShell)
open RH.GolayTheta (qrPerm mem_golayWords_iff mem_sheet0_iff dot_comp_perm comp_perm_injective finite_dot_self)

/-! ## 1. The tree's coordinate series, and coordinatewise counts -/

/-- The tree's `clsPS` is `fullSq`. -/
theorem clsPS_eq (a : ZMod 2) : clsPS a = fullSq a := rfl

/-- The integers `j` with `q j` and `j² = N`. -/
noncomputable def clsQ (q : ℤ → Prop) [DecidablePred q] (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N : ℤ)) N).filter fun j : ℤ => q j ∧ j * j = N

/-- `Σ_{q j} X^{j²}`. -/
noncomputable def seriesQ (q : ℤ → Prop) [DecidablePred q] : PowerSeries ℤ :=
  PowerSeries.mk fun N => ((clsQ q N).card : ℤ)

theorem mem_clsQ {q : ℤ → Prop} [DecidablePred q] {N : ℕ} {j : ℤ} : j ∈ clsQ q N ↔ q j ∧ j * j = N := by
  rw [clsQ, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_Icc.2 (abs_le_of_mul_self h.2), h⟩⟩

theorem abs_le_of_mul_self_le {j : ℤ} {N : ℕ} (h : j * j ≤ N) : -(N : ℤ) ≤ j ∧ j ≤ N := by
  constructor <;> nlinarith [Int.le_self_sq j, Int.le_self_sq (-j)]

/-- The vectors of `ℤ²⁴` with every coordinate in `q` and norm `N`. -/
noncomputable def vecQ (q : ℤ → Prop) [DecidablePred q] (N : ℕ) : Finset (Fin 24 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N).filter fun y => (∀ i, q (y i)) ∧ y ⬝ᵥ y = N

theorem mem_vecQ {q : ℤ → Prop} [DecidablePred q] {N : ℕ} {y : Fin 24 → ℤ} :
    y ∈ vecQ q N ↔ (∀ i, q (y i)) ∧ y ⬝ᵥ y = N := by
  rw [vecQ, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le_of_mul_self_le ?_), h⟩⟩
  rw [← h.2]
  exact Finset.single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg (y i)) (Finset.mem_univ i)

/-- **A coordinatewise condition is a power**: `#{y : every yᵢ in q, y · y = N} = coeff_N (Σ_{q j} X^{j²})²⁴`. -/
theorem card_vecQ (q : ℤ → Prop) [DecidablePred q] (N : ℕ) :
    ((vecQ q N).card : ℤ) = PowerSeries.coeff N (seriesQ q ^ 24) := by
  classical
  rw [show seriesQ q ^ 24 = ∏ _i : Fin 24, seriesQ q by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    PowerSeries.coeff_prod]
  let sq : (Fin 24 → ℤ) → (Fin 24 →₀ ℕ) := fun y => Finsupp.equivFunOnFinite.symm fun i => (y i * y i).toNat
  have hsq : ∀ y i, ((sq y i : ℕ) : ℤ) = y i * y i := fun y i => Int.toNat_of_nonneg (mul_self_nonneg _)
  have hmaps : ∀ y ∈ vecQ q N, sq y ∈ Finset.finsuppAntidiag Finset.univ N := by
    intro y hy
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have h := (mem_vecQ.1 hy).2
    have h' : ((∑ i, sq y i : ℕ) : ℤ) = N := by
      rw [← h, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => hsq y i
    exact_mod_cast h'
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hfib : (vecQ q N).filter (fun y => sq y = l) = Fintype.piFinset fun i => clsQ q (l i) := by
    ext y
    rw [Finset.mem_filter, Fintype.mem_piFinset, mem_vecQ]
    constructor
    · rintro ⟨⟨hw, -⟩, rfl⟩ i
      exact mem_clsQ.2 ⟨hw i, (hsq y i).symm⟩
    · intro h
      have hl' := (Finset.mem_finsuppAntidiag.1 hl).1
      refine ⟨⟨fun i => (mem_clsQ.1 (h i)).1, ?_⟩, ?_⟩
      · rw [← hl', Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => (mem_clsQ.1 (h i)).2
      · ext i
        have := hsq y i
        rw [(mem_clsQ.1 (h i)).2] at this
        exact_mod_cast this
  rw [hfib, Fintype.card_piFinset, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [seriesQ, PowerSeries.coeff_mk]

/-! ## 2. The Golay code of `RH.TwoSheets` has 4096 words -/

/-- The indicator of a set of coordinates, moved by `qrPerm` to the coordinates of `golayLeech`. -/
def chi (c : Finset (Fin 24)) : Fin 24 → ZMod 2 := fun i => if qrPerm i ∈ c then 1 else 0

theorem mem_codeOf_iff (c : Finset (Fin 24)) : c ∈ codeOf 24 golayWords ↔ chi c ∈ rowCode golayLeech := by
  have h := mem_golayWords_iff (· ∈ c)
  rwa [Finset.filter_mem_eq_inter, Finset.univ_inter] at h

theorem zmod2_cases' : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem chi_injective : Function.Injective chi := by
  intro c d h
  ext j
  have := congrFun h (qrPerm.symm j)
  simp only [chi, Equiv.apply_symm_apply] at this
  by_cases hc : j ∈ c <;> by_cases hd : j ∈ d <;> simp_all

theorem codeOf_ncard : (codeOf 24 golayWords).ncard = 4096 := by
  have himg : chi '' codeOf 24 golayWords = (rowCode golayLeech : Set (Fin 24 → ZMod 2)) := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (mem_codeOf_iff c).1 hc
    · intro hw
      have e : chi (Finset.univ.filter fun j => w (qrPerm.symm j) = 1) = w := by
        funext i
        simp only [chi, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        rcases zmod2_cases' (w i) with h | h <;> simp [h]
      exact ⟨_, (mem_codeOf_iff _).2 (by rw [e]; exact hw), e⟩
  rw [← Set.ncard_image_of_injective _ chi_injective, himg, ← Nat.card_coe_set_eq]
  exact golayLeech_card

/-! ## 3. The odd sheet: `#sheetB(n) = 4096 R(n)` -/

/-- The representatives of the odd sheet: every coordinate `≡ 1 (mod 4)`, norm `16n`. -/
def repSet (n : ℕ) : Set (Fin 24 → ℤ) := {x | (∀ i, x i % 4 = 1) ∧ x ⬝ᵥ x = 16 * (n : ℤ)}

/-- `ε_c x`: the signs on `c` changed. -/
def signs (c : Finset (Fin 24)) (x : Fin 24 → ℤ) : Fin 24 → ℤ := fun i => if i ∈ c then -x i else x i

theorem eq_of_mod4 {x : Fin 24 → ℤ} (hx : ∀ i, x i % 4 = 1) (i : Fin 24) : x i = 1 + 4 * (x i / 4) := by
  have := hx i
  omega

theorem sum_mod4 (s : Finset (Fin 24)) {x : Fin 24 → ℤ} (hx : ∀ i, x i % 4 = 1) :
    ∑ i ∈ s, x i = s.card + 4 * ∑ i ∈ s, x i / 4 := by
  calc ∑ i ∈ s, x i = ∑ i ∈ s, (1 + 4 * (x i / 4)) := Finset.sum_congr rfl fun i _ => eq_of_mod4 hx i
    _ = s.card + 4 * ∑ i ∈ s, x i / 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.mul_sum]
      simp

theorem dot_mod4 {x : Fin 24 → ℤ} (hx : ∀ i, x i % 4 = 1) :
    x ⬝ᵥ x = 24 + 8 * ∑ i, x i / 4 + 16 * ∑ i, (x i / 4) ^ 2 := by
  calc x ⬝ᵥ x = ∑ i, (1 + 8 * (x i / 4) + 16 * (x i / 4) ^ 2) := by
        unfold dotProduct
        exact Finset.sum_congr rfl fun i _ => by linear_combination (x i + 1 + 4 * (x i / 4)) * eq_of_mod4 hx i
    _ = 24 + 8 * ∑ i, x i / 4 + 16 * ∑ i, (x i / 4) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum]
      simp

/-- On the representatives, `Σx ≡ 4 (mod 8)` holds by itself. -/
theorem sum_mod8_of_rep {x : Fin 24 → ℤ} (hx : ∀ i, x i % 4 = 1) {n : ℕ} (hn : x ⬝ᵥ x = 16 * (n : ℤ)) :
    (∑ i, x i) % 8 = 4 := by
  have h1 := sum_mod4 Finset.univ hx
  have h2 := dot_mod4 hx
  rw [Finset.card_univ, Fintype.card_fin] at h1
  push_cast at h1
  omega

theorem sum_signs (c : Finset (Fin 24)) (x : Fin 24 → ℤ) : ∑ i, signs c x i = ∑ i, x i - 2 * ∑ i ∈ c, x i := by
  have h : ∀ i, signs c x i = x i - 2 * (if i ∈ c then x i else 0) := fun i => by
    unfold signs
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter]

theorem sq_signs (c : Finset (Fin 24)) (x : Fin 24 → ℤ) : ∑ i, signs c x i ^ 2 = x ⬝ᵥ x := by
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _ => by unfold signs; split_ifs <;> ring

theorem signs_mem {c : Finset (Fin 24)} (hc : c ∈ codeOf 24 golayWords) {x : Fin 24 → ℤ} {n : ℕ}
    (hx : x ∈ repSet n) :
    signs c x ∈ {y | y ∈ sheetB (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 16 * (n : ℤ)} := by
  obtain ⟨hx4, hxx⟩ := hx
  have hfilt : Finset.univ.filter (fun i => signs c x i % 4 = 3) = c := by
    ext i
    have := hx4 i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, signs]
    by_cases hi : i ∈ c
    · rw [if_pos hi]
      exact ⟨fun _ => hi, fun _ => by omega⟩
    · rw [if_neg hi]
      exact ⟨fun h => by omega, fun h => absurd h hi⟩
  refine ⟨⟨fun i => ?_, by rw [hfilt]; exact hc, ?_⟩, by rw [sq_signs]; exact hxx⟩
  · have := hx4 i
    rw [Int.odd_iff]
    unfold signs
    split_ifs <;> omega
  · have hs := sum_signs c x
    have h8 := sum_mod8_of_rep hx4 hxx
    have hcs := sum_mod4 c hx4
    have hcard := RH.TwoSheets.golay_doublyEven c hc
    omega

theorem signs_injOn (n : ℕ) :
    Set.InjOn (fun p : Finset (Fin 24) × (Fin 24 → ℤ) => signs p.1 p.2) (codeOf 24 golayWords ×ˢ repSet n) := by
  rintro ⟨c, x⟩ ⟨-, hx⟩ ⟨d, y⟩ ⟨-, hy⟩ h
  have hi : ∀ i, signs c x i = signs d y i := fun i => congrFun h i
  have hcd : c = d := by
    ext i
    have := hi i
    have h1 : x i % 4 = 1 := hx.1 i
    have h2 : y i % 4 = 1 := hy.1 i
    unfold signs at this
    by_cases hc : i ∈ c <;> by_cases hd : i ∈ d
    · exact ⟨fun _ => hd, fun _ => hc⟩
    · exfalso
      rw [if_pos hc, if_neg hd] at this
      omega
    · exfalso
      rw [if_neg hc, if_pos hd] at this
      omega
    · exact ⟨fun h => absurd h hc, fun h => absurd h hd⟩
  subst hcd
  refine Prod.ext rfl (funext fun i => ?_)
  have := hi i
  unfold signs at this
  split_ifs at this <;> linarith

theorem sheetB_shell_eq (n : ℕ) :
    {y | y ∈ sheetB (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 16 * (n : ℤ)} =
      (fun p : Finset (Fin 24) × (Fin 24 → ℤ) => signs p.1 p.2) '' (codeOf 24 golayWords ×ˢ repSet n) := by
  ext y
  constructor
  · rintro ⟨⟨hodd, hc, -⟩, hy⟩
    set c := Finset.univ.filter fun i => y i % 4 = 3 with hcdef
    have hrep : ∀ i, signs c y i % 4 = 1 := by
      intro i
      have := Int.odd_iff.1 (hodd i)
      by_cases h : i ∈ c
      · have h' : y i % 4 = 3 := by
          rw [hcdef, Finset.mem_filter] at h
          exact h.2
        simp only [signs, if_pos h]
        omega
      · have h' : ¬ y i % 4 = 3 := by
          rw [hcdef, Finset.mem_filter] at h
          exact fun h3 => h ⟨Finset.mem_univ _, h3⟩
        simp only [signs, if_neg h]
        omega
    have hdot : signs c y ⬝ᵥ signs c y = ∑ i, y i ^ 2 := by
      unfold dotProduct
      exact Finset.sum_congr rfl fun i _ => by unfold signs; split_ifs <;> ring
    have hback : signs c (signs c y) = y := by
      funext i
      unfold signs
      split_ifs <;> ring
    exact ⟨(c, signs c y), ⟨hc, hrep, by rw [hdot, hy]⟩, hback⟩
  · rintro ⟨⟨c, x⟩, ⟨hc, hx⟩, rfl⟩
    exact signs_mem hc hx

/-- **The odd sheet is the Golay sign group times its representatives**: `#sheetB(n) = 4096 R(n)`. -/
theorem sheetB_ncard (n : ℕ) :
    {y | y ∈ sheetB (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 16 * (n : ℤ)}.ncard = 4096 * (repSet n).ncard := by
  rw [sheetB_shell_eq, (signs_injOn n).ncard_image, Set.ncard_prod, codeOf_ncard]

theorem repSet_eq (n : ℕ) : repSet n = ↑(vecQ (fun j => j % 4 = 1) (16 * n)) := by
  ext x
  rw [Finset.mem_coe, mem_vecQ]
  simp only [repSet, Set.mem_ofPred_eq]
  push_cast
  rfl

/-- `R(n) = coeff_{16n}(P²⁴)`. -/
theorem repSet_ncard (n : ℕ) : ((repSet n).ncard : ℤ) = PowerSeries.coeff (16 * n) (quarterSq ^ 24) := by
  rw [repSet_eq, Set.ncard_coe_finset, card_vecQ]
  rfl

/-- **`8 ∣ R(n)`** for every `n`. -/
theorem eight_dvd_repSet (n : ℕ) : (8 : ℤ) ∣ (repSet n).ncard := by
  rw [repSet_ncard]
  exact quarter_dvd_eight n

/-! ## 4. The even sheet at odd `n`: `2 #Λ₀(n) = coeff_{4n}(W_C(E, O) − E²⁴)` -/

/-- `sheet0` is the Leech half `Λ₀` (`RH.GolayTheta.mem_sheet0_iff`), shell by shell. -/
theorem sheet0_ncard_eq (n : ℕ) :
    {y | y ∈ sheet0 (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 4 * (n : ℤ)}.ncard =
      {y : Fin 24 → ℤ | y ∈ leechHalf ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard := by
  rw [← Set.ncard_image_of_injective _ comp_perm_injective]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨(mem_sheet0_iff y).1 hy, (dot_comp_perm y).trans h⟩
  · rintro ⟨hx, h⟩
    have hzz : (x ∘ qrPerm.symm) ∘ qrPerm = x := by
      funext i
      simp
    refine ⟨x ∘ qrPerm.symm, ⟨(mem_sheet0_iff _).2 (by rw [hzz]; exact hx), ?_⟩, hzz⟩
    rw [← dot_comp_perm, hzz]
    exact h

/-- An index where `w` is not `0`, when there is one. -/
noncomputable def pick (w : Fin 24 → ZMod 2) : Fin 24 := if h : ∃ i, w i ≠ 0 then h.choose else 0

theorem pick_spec {w : Fin 24 → ZMod 2} (hw : w ≠ 0) : w (pick w) ≠ 0 := by
  have h : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  rw [pick, dif_pos h]
  exact h.choose_spec

/-- **The sign of one odd coordinate changed** (at `pick (redN y)`, which the change does not move). -/
noncomputable def flip (y : Fin 24 → ℤ) : Fin 24 → ℤ := fun j => if j = pick (redN 24 y) then -y j else y j

theorem redN_flip (y : Fin 24 → ℤ) : redN 24 (flip y) = redN 24 y := by
  funext j
  simp only [redN_apply, flip]
  split_ifs <;> simp

theorem flip_flip (y : Fin 24 → ℤ) : flip (flip y) = y := by
  funext j
  show (if j = pick (redN 24 (flip y)) then -flip y j else flip y j) = y j
  rw [redN_flip]
  unfold flip
  split_ifs <;> ring

theorem flip_injective : Function.Injective flip := Function.LeftInverse.injective flip_flip

theorem dot_flip (y : Fin 24 → ℤ) : flip y ⬝ᵥ flip y = y ⬝ᵥ y := by
  unfold dotProduct
  exact Finset.sum_congr rfl fun j _ => by unfold flip; split_ifs <;> ring

theorem sum_flip (y : Fin 24 → ℤ) : ∑ j, flip y j = ∑ j, y j - 2 * y (pick (redN 24 y)) := by
  have h : ∀ j, flip y j = y j - 2 * (if j = pick (redN 24 y) then y j else 0) := fun j => by
    unfold flip
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp

theorem odd_pick {y : Fin 24 → ℤ} (hy : redN 24 y ≠ 0) : y (pick (redN 24 y)) % 2 = 1 := by
  have h := pick_spec hy
  rw [redN_apply] at h
  have h2 : ¬ (2 : ℤ) ∣ y (pick (redN 24 y)) := fun hd => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hd)
  omega

/-- The vectors `2z` of norm `4n`, `n` odd, have `Σ ≡ 2 (mod 4)`: `Σz ≡ z · z = n (mod 2)`. -/
theorem not_four_dvd_of_even {y : Fin 24 → ℤ} (hy : redN 24 y = 0) {n : ℕ} (hn : n % 2 = 1)
    (hd : y ⬝ᵥ y = 4 * (n : ℤ)) : ¬ (4 : ℤ) ∣ ∑ i, y i := by
  have he : ∀ i, y i = 2 * (y i / 2) := fun i => by
    have h := congrFun hy i
    rw [redN_apply, Pi.zero_apply] at h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
    omega
  have hs : ∑ i, y i = 2 * ∑ i, y i / 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => he i
  have hq : y ⬝ᵥ y = 4 * ∑ i, (y i / 2) ^ 2 := by
    unfold dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by linear_combination (y i + 2 * (y i / 2)) * he i
  have hpar : (2 : ℤ) ∣ ∑ i, (y i / 2) ^ 2 - ∑ i, y i / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (y i / 2)
    exact ⟨k, by linear_combination hk⟩
  omega

/-- **The sign-change pairing on the even sheet**: at odd `n`, `2 #Λ₀(n) + #(2ℤ)²⁴(n) = #N(A₁²⁴)(n)`. -/
theorem two_mul_leechHalf_shell {n : ℕ} (hn : n % 2 = 1) :
    2 * {y : Fin 24 → ℤ | y ∈ leechHalf ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard +
      {y : Fin 24 → ℤ | redN 24 y = 0 ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard =
      {y : Fin 24 → ℤ | y ∈ constrA golayLeech ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard := by
  set S := {y : Fin 24 → ℤ | y ∈ constrA golayLeech ∧ y ⬝ᵥ y = 4 * (n : ℤ)}
  set H := {y : Fin 24 → ℤ | y ∈ leechHalf ∧ y ⬝ᵥ y = 4 * (n : ℤ)}
  set Z := {y : Fin 24 → ℤ | redN 24 y = 0 ∧ y ⬝ᵥ y = 4 * (n : ℤ)}
  set T := {y : Fin 24 → ℤ | (y ∈ constrA golayLeech ∧ ¬ (4 : ℤ) ∣ ∑ i, y i) ∧ y ⬝ᵥ y = 4 * (n : ℤ)}
  have hfin : ∀ p : (Fin 24 → ℤ) → Prop, {y : Fin 24 → ℤ | p y ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.Finite := fun p =>
    (finite_dot_self (4 * n)).subset fun x hx => by
      show x ⬝ᵥ x = ((4 * n : ℕ) : ℤ)
      rw [hx.2]
      push_cast
      rfl
  have hZT : Z ⊆ T := by
    rintro y ⟨hy, hd⟩
    refine ⟨⟨?_, not_four_dvd_of_even hy hn hd⟩, hd⟩
    show redN 24 y ∈ rowCode golayLeech
    rw [hy]
    exact (rowCode golayLeech).zero_mem
  have hS : S = H ∪ T := by
    ext y
    simp only [S, H, T, Set.mem_ofPred_eq, Set.mem_union, mem_leechHalf]
    by_cases h4 : (4 : ℤ) ∣ ∑ i, y i <;> tauto
  have hdisj : Disjoint H T := by
    rw [Set.disjoint_left]
    rintro y ⟨hy, -⟩ ⟨⟨-, h4⟩, -⟩
    exact h4 (mem_leechHalf.1 hy).2
  have himg : flip '' H = T \ Z := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
      have hx0 : redN 24 x ≠ 0 := fun h0 => (hZT ⟨h0, hd⟩).1.2 (mem_leechHalf.1 hx).2
      have hodd := odd_pick hx0
      have hsum := sum_flip x
      have h4 := (mem_leechHalf.1 hx).2
      refine ⟨⟨⟨?_, fun h => ?_⟩, by rw [dot_flip, hd]⟩, fun h => hx0 ?_⟩
      · show redN 24 (flip x) ∈ rowCode golayLeech
        rw [redN_flip]
        exact (mem_leechHalf.1 hx).1
      · omega
      · rw [← redN_flip]
        exact h.1
    · rintro ⟨⟨⟨hy, h4⟩, hd⟩, hz⟩
      have hy0 : redN 24 y ≠ 0 := fun h0 => hz ⟨h0, hd⟩
      have hodd := odd_pick hy0
      have hsum := sum_flip y
      have h2 := two_dvd_sum hy
      refine ⟨flip y, ⟨mem_leechHalf.2 ⟨?_, ?_⟩, by rw [dot_flip, hd]⟩, flip_flip y⟩
      · show redN 24 (flip y) ∈ rowCode golayLeech
        rw [redN_flip]
        exact hy
      · omega
  have hH : H.ncard = (T \ Z).ncard := by rw [← himg, Set.ncard_image_of_injective _ flip_injective]
  have hT : (T \ Z).ncard + Z.ncard = T.ncard := Set.ncard_sdiff_add_ncard_of_subset hZT (hfin _)
  have hS' : S.ncard = H.ncard + T.ncard := by
    rw [hS, Set.ncard_union_eq hdisj (hfin _) (hfin _)]
  omega

/-- The weight enumerator of the tree's Golay code. -/
theorem wEnum_golay (x y : PowerSeries ℤ) : wEnum golayLeech x y =
    x ^ 24 + (759 * (x ^ 16 * y ^ 8) + 2576 * (x ^ 12 * y ^ 12) + 759 * (x ^ 8 * y ^ 16) + y ^ 24) := by
  rw [wEnum_eq_sum]
  simp only [golayLeech_wcount, Finset.sum_range_succ, Finset.sum_range_zero, golayA]
  norm_num
  ring

/-- What the dodecads, the 16-sets and the whole set contribute to the even sheet, over `2¹⁵`. -/
noncomputable def rest (n : ℕ) : ℤ :=
  161 * PowerSeries.coeff (4 * n) (fullSq 0 ^ 12 * posSq 1 ^ 12) +
    759 * PowerSeries.coeff (4 * n) (fullSq 0 ^ 8 * posSq 1 ^ 16) + 256 * PowerSeries.coeff (4 * n) (posSq 1 ^ 24)

/-- **The even sheet at odd `n`**: `#sheet0(n) = 759 · 2⁷ · C(n) + 2¹⁵ rest(n)`. -/
theorem sheet0_ncard {n : ℕ} (hn : n % 2 = 1) :
    ({y | y ∈ sheet0 (codeOf 24 golayWords) ∧ ∑ i, y i ^ 2 = 4 * (n : ℤ)}.ncard : ℤ) =
      759 * 128 * octad n + 32768 * rest n := by
  have h := two_mul_leechHalf_shell hn
  have hS : ({y : Fin 24 → ℤ | y ∈ constrA golayLeech ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard : ℤ) =
      PowerSeries.coeff (4 * n) (wEnum golayLeech (fullSq 0) (fullSq 1)) := by
    rw [← rA_eq_int, rA_eq_coeff golayLeech typeII_golay.inj]
    rfl
  have hZ : ({y : Fin 24 → ℤ | redN 24 y = 0 ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard : ℤ) =
      PowerSeries.coeff (4 * n) (fullSq 0 ^ 24) := by
    have e : {y : Fin 24 → ℤ | redN 24 y = 0 ∧ y ⬝ᵥ y = 4 * (n : ℤ)} = ↑(cosetF (0 : Fin 24 → ZMod 2) (4 * n)) := by
      ext y
      rw [Finset.mem_coe, mem_cosetF]
      push_cast
      rfl
    rw [e, Set.ncard_coe_finset, card_cosetF, show (∏ i : Fin 24, clsPS ((0 : Fin 24 → ZMod 2) i)) = fullSq 0 ^ 24 by
      show ∏ _i : Fin 24, clsPS 0 = fullSq 0 ^ 24
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl]
  have hser := sheet0Series n
  rw [wEnum_golay, map_add] at hS
  rw [sheet0_ncard_eq]
  have h' : (2 * {y : Fin 24 → ℤ | y ∈ leechHalf ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard : ℤ) +
      {y : Fin 24 → ℤ | redN 24 y = 0 ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard =
      {y : Fin 24 → ℤ | y ∈ constrA golayLeech ∧ y ⬝ᵥ y = 4 * (n : ℤ)}.ncard := by exact_mod_cast h
  rw [hS, hZ] at h'
  unfold rest
  linarith

/-! ## 5. The shell -/

/-- **The Leech shell at odd `n`, by its two sheets**: `golayShell n = 759 · 2⁷ · C(n) + 2¹⁵ rest(n) + 2¹² R(n)`. -/
theorem golayShell_sheets {n : ℕ} (hn : n % 2 = 1) :
    (golayShell n : ℤ) = 759 * 128 * octad n + 32768 * rest n + 4096 * (repSet n).ncard := by
  have h0 := sheet0_ncard hn
  have hB := sheetB_ncard n
  rw [golayShell, Nat.cast_add, h0, hB]
  push_cast
  ring

end RH.ShellTwoAdic

#print axioms RH.ShellTwoAdic.clsPS_eq
#print axioms RH.ShellTwoAdic.card_vecQ
#print axioms RH.ShellTwoAdic.codeOf_ncard
#print axioms RH.ShellTwoAdic.sum_mod8_of_rep
#print axioms RH.ShellTwoAdic.signs_mem
#print axioms RH.ShellTwoAdic.signs_injOn
#print axioms RH.ShellTwoAdic.sheetB_shell_eq
#print axioms RH.ShellTwoAdic.sheetB_ncard
#print axioms RH.ShellTwoAdic.repSet_ncard
#print axioms RH.ShellTwoAdic.eight_dvd_repSet
#print axioms RH.ShellTwoAdic.sheet0_ncard_eq
#print axioms RH.ShellTwoAdic.flip_flip
#print axioms RH.ShellTwoAdic.sum_flip
#print axioms RH.ShellTwoAdic.not_four_dvd_of_even
#print axioms RH.ShellTwoAdic.two_mul_leechHalf_shell
#print axioms RH.ShellTwoAdic.wEnum_golay
#print axioms RH.ShellTwoAdic.sheet0_ncard
#print axioms RH.ShellTwoAdic.golayShell_sheets
