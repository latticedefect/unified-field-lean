import Vendor.Whole.Dec29.FractalFabric.Clog
import Vendor.Whole.Dec29.TwistedTorus.Gap
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The clog floor on the twisted box: the tunnelling rate, explicit

`RH.Clog.clog_floor` puts two crossed units of flux on the cube `(ℤ/L)⁴` and finds that they cost at least `2`, whatever `L`. Here the same fold
is done on any finite lattice with four commuting shifts of periods `n₀, n₁, n₂, n₃`, and then on the twisted box `t × a × l × l` of
`Dec29/TwistedTorus`, where the second unit of flux is the one whose box `Z1` is the tunnelling amplitude (`RH.TwistedTorus.Z1_small`, with a `δ`
from compactness).

* `line_link_le`, `line_line_le`, `sheet_le`, `sheet_sq`: the four lines through a site commute, up to the sign of each sheet, to within what the
  faces of the sheet cost; Cauchy–Schwarz on the `n_μ n_ν` faces of a sheet.
* **`fold`**: summed over the sites, the one-site field of the four lines costs at most `P²` times the action, where `P` bounds every product
  `n_μ n_ν`. With `RH.Clog.unit_two`, **`floor`**: `2 |X| ≤ P² · action`.
* **`box_action_floor`**: on the box with both units of twist, the action of every field is at least `2 t a l² / P²`, `P` the largest product of
  two sides. On the cube it is `2`, as in `clog_floor`.
* **`Z1_explicit`**: `Z1 ≤ exp(−β · 2 t a l² / P²)`. The `δ` of `Z1_small` is now a number: the tunnelling rate of the flux is at least
  `2 l² / (t a)` when `t a` is the largest product.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ClogBox

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.Clog

/-! ## Lines on a lattice with four commuting shifts -/

section general

variable {X : Type} (sh : Fin 4 → Equiv.Perm X)

/-- `i` steps in the direction `μ`. -/
def stp (μ : Fin 4) (i : ℕ) (x : X) : X := (sh μ)^[i] x

theorem stp_succ (μ : Fin 4) (i : ℕ) (x : X) : stp sh μ (i + 1) x = stp sh μ i (sh μ x) := by
  unfold stp; rw [Function.iterate_succ_apply]

/-- The line of `k` links in the direction `μ` from `x`. -/
def lineG (U : X → Fin 4 → SUN 2) (μ : Fin 4) : ℕ → X → SUN 2
  | 0, _ => 1
  | k + 1, x => U x μ * lineG U μ k (sh μ x)

/-- The holonomy of a face. -/
def hol (U : X → Fin 4 → SUN 2) (x : X) (μ ν : Fin 4) : SUN 2 := U x μ * U (sh μ x) ν * (U (sh ν x) μ)⁻¹ * (U x ν)⁻¹

/-- How far a face is from its sign. -/
def offG (U : X → Fin 4 → SUN 2) (b : X → ZMod 2) (μ ν : Fin 4) (x : X) : ℝ := far (hol sh U x μ ν) (cs (b x))

variable {sh}

/-- Moving one link of direction `ν` across a line of direction `μ`. -/
theorem line_link_le (hc : ∀ μ ν x, sh μ (sh ν x) = sh ν (sh μ x)) (U : X → Fin 4 → SUN 2) (b : X → ZMod 2) (μ ν : Fin 4) (k : ℕ) (x : X) :
    far (lineG sh U μ k x * U (stp sh μ k x) ν) (cs (∑ i ∈ range k, b (stp sh μ i x)) * (U x ν * lineG sh U μ k (sh ν x))) ≤
      ∑ i ∈ range k, offG sh U b μ ν (stp sh μ i x) := by
  induction k generalizing x with
  | zero => simp [lineG, stp, cs_zero, far_self]
  | succ k ih =>
    set M := lineG sh U μ k (sh μ (sh ν x)) with hM
    set s := ∑ i ∈ range k, b (stp sh μ i (sh μ x)) with hs
    have e1 : lineG sh U μ (k + 1) x * U (stp sh μ (k + 1) x) ν = U x μ * (lineG sh U μ k (sh μ x) * U (stp sh μ k (sh μ x)) ν) := by
      rw [stp_succ, lineG, mul_assoc]
    have e2 : cs (∑ i ∈ range (k + 1), b (stp sh μ i x)) * (U x ν * lineG sh U μ (k + 1) (sh ν x)) = cs s * (cs (b x) * (U x ν * U (sh ν x) μ)) * M := by
      rw [sum_range_succ', cs_add, lineG, hM, hc μ ν x]
      simp only [stp_succ, mul_assoc]; rfl
    have e3 : U x μ * (cs s * (U (sh μ x) ν * M)) = cs s * (U x μ * U (sh μ x) ν) * M := by
      rw [← mul_assoc, ← cs_comm]; simp only [mul_assoc]
    rw [e1, e2, sum_range_succ']
    refine (far_tri _ (U x μ * (cs s * (U (sh μ x) ν * M))) _).trans (add_le_add ?_ ?_)
    · rw [far_left, hM, hc μ ν x]; simpa only [stp_succ] using ih (sh μ x)
    · rw [e3, far_right, far_left, ← far_right (U x ν * U (sh ν x) μ)⁻¹, mul_inv_cancel_right]
      refine le_of_eq ?_
      show far _ _ = far (hol sh U x μ ν) (cs (b x))
      unfold hol
      rw [mul_inv_rev]; simp only [mul_assoc]

/-- Moving a line of direction `μ` along a line of direction `ν`. -/
theorem line_line_le {U : X → Fin 4 → SUN 2} {S : X → ZMod 2} {ε : X → ℝ} {μ ν : Fin 4} {m : ℕ}
    (hS : ∀ x, far (lineG sh U μ m x * U x ν) (cs (S x) * (U x ν * lineG sh U μ m (sh ν x))) ≤ ε x) (j : ℕ) (x : X) :
    far (lineG sh U μ m x * lineG sh U ν j x) (cs (∑ i ∈ range j, S (stp sh ν i x)) * (lineG sh U ν j x * lineG sh U μ m (stp sh ν j x))) ≤
      ∑ i ∈ range j, ε (stp sh ν i x) := by
  induction j generalizing x with
  | zero => simp [lineG, stp, cs_zero, far_self]
  | succ j ih =>
    set y := sh ν x with hy
    set s := ∑ i ∈ range j, S (stp sh ν i y) with hs
    have e1 : lineG sh U μ m x * lineG sh U ν (j + 1) x = lineG sh U μ m x * U x ν * lineG sh U ν j y := by rw [lineG, mul_assoc]
    have e2 : cs (∑ i ∈ range (j + 1), S (stp sh ν i x)) * (lineG sh U ν (j + 1) x * lineG sh U μ m (stp sh ν (j + 1) x)) =
        cs (S x) * U x ν * (cs s * (lineG sh U ν j y * lineG sh U μ m (stp sh ν j y))) := by
      rw [sum_range_succ', cs_add, cs_comm _ (cs _), lineG, stp_succ]
      simp only [stp_succ, mul_assoc]
      rw [← mul_assoc (U x ν) (cs s), ← cs_comm]; simp only [mul_assoc]; rfl
    have e3 : cs (S x) * (U x ν * lineG sh U μ m y) * lineG sh U ν j y = cs (S x) * U x ν * (lineG sh U μ m y * lineG sh U ν j y) := by
      simp only [mul_assoc]
    rw [e1, e2, sum_range_succ', add_comm]
    simp only [stp_succ]
    refine (far_tri _ (cs (S x) * (U x ν * lineG sh U μ m y) * lineG sh U ν j y) _).trans (add_le_add ?_ ?_)
    · rw [far_right]; exact hS x
    · rw [e3, far_left]; exact ih y

variable (sh) in
/-- The sum of the signs over the sheet of the plane `μ ν` through `x`. -/
def sheetG (n : Fin 4 → ℕ) (b : X → ZMod 2) (μ ν : Fin 4) (x : X) : ZMod 2 :=
  ∑ j ∈ range (n ν), ∑ i ∈ range (n μ), b (stp sh μ i (stp sh ν j x))

variable {n : Fin 4 → ℕ}

/-- **Round a sheet the two closed lines commute, up to its sign, to within the sum of the distances of its faces.** -/
theorem sheet_le (hc : ∀ μ ν x, sh μ (sh ν x) = sh ν (sh μ x)) (hp : ∀ μ x, stp sh μ (n μ) x = x) (U : X → Fin 4 → SUN 2) (b : X → ZMod 2)
    (μ ν : Fin 4) (x : X) :
    far (lineG sh U μ (n μ) x * lineG sh U ν (n ν) x) (cs (sheetG sh n b μ ν x) * (lineG sh U ν (n ν) x * lineG sh U μ (n μ) x)) ≤
      ∑ j ∈ range (n ν), ∑ i ∈ range (n μ), offG sh U b μ ν (stp sh μ i (stp sh ν j x)) := by
  have h1 : ∀ x, far (lineG sh U μ (n μ) x * U x ν) (cs (∑ i ∈ range (n μ), b (stp sh μ i x)) * (U x ν * lineG sh U μ (n μ) (sh ν x))) ≤
      ∑ i ∈ range (n μ), offG sh U b μ ν (stp sh μ i x) := fun x => by
    have := line_link_le hc U b μ ν (n μ) x
    rwa [hp] at this
  have h2 := line_line_le h1 (n ν) x
  rwa [hp] at h2

theorem sheet_sq (hc : ∀ μ ν x, sh μ (sh ν x) = sh ν (sh μ x)) (hp : ∀ μ x, stp sh μ (n μ) x = x) (U : X → Fin 4 → SUN 2) (b : X → ZMod 2)
    (μ ν : Fin 4) (x : X) :
    far (lineG sh U μ (n μ) x * lineG sh U ν (n ν) x) (cs (sheetG sh n b μ ν x) * (lineG sh U ν (n ν) x * lineG sh U μ (n μ) x)) ^ 2 ≤
      ((n μ : ℝ) * n ν) * ∑ j ∈ range (n ν), ∑ i ∈ range (n μ), offG sh U b μ ν (stp sh μ i (stp sh ν j x)) ^ 2 := by
  calc _ ≤ (∑ j ∈ range (n ν), ∑ i ∈ range (n μ), offG sh U b μ ν (stp sh μ i (stp sh ν j x))) ^ 2 :=
        pow_le_pow_left₀ (far_nonneg _ _) (sheet_le hc hp U b μ ν x) 2
    _ ≤ n ν * ∑ j ∈ range (n ν), (∑ i ∈ range (n μ), offG sh U b μ ν (stp sh μ i (stp sh ν j x))) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := range (n ν)) (f := fun j => ∑ i ∈ range (n μ), offG sh U b μ ν (stp sh μ i (stp sh ν j x)))
    _ ≤ n ν * ∑ j ∈ range (n ν), (n μ * ∑ i ∈ range (n μ), offG sh U b μ ν (stp sh μ i (stp sh ν j x)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
        simpa using sq_sum_le_card_mul_sum_sq (s := range (n μ)) (f := fun i => offG sh U b μ ν (stp sh μ i (stp sh ν j x)))
    _ = _ := by rw [← mul_sum]; ring

/-! ## From the lattice to one site -/

variable [Fintype X]

variable (sh) in
/-- The action with the signs `b` on the faces. -/
def actG (U : X → Fin 4 → SUN 2) (b : X → Fin 4 → Fin 4 → ZMod 2) : ℝ :=
  ∑ x : X, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), cost (b x μ ν) (hol sh U x μ ν)

lemma cost_nonneg (s : ZMod 2) (P : SUN 2) : 0 ≤ cost s P := by rw [cost_far]; positivity

lemma sum_stp (f : X → ℝ) (μ ν : Fin 4) (i j : ℕ) : ∑ x, f (stp sh μ i (stp sh ν j x)) = ∑ x, f x := by
  unfold stp
  simp only [Equiv.Perm.iterate_eq_pow]
  rw [Equiv.sum_comp (sh ν ^ j) (fun y => f ((sh μ ^ i) y)), Equiv.sum_comp (sh μ ^ i) f]

/-- **A box never makes the flux cheaper than a point**: summed over the sites, the four closed lines through a site cost, as a field on one
site, at most `(n_μ n_ν)²` times what the faces of the plane `μ ν` cost. -/
theorem fold (hc : ∀ μ ν x, sh μ (sh ν x) = sh ν (sh μ x)) (hp : ∀ μ x, stp sh μ (n μ) x = x) (tw : Tw) (b : X → Fin 4 → Fin 4 → ZMod 2)
    (hsign : ∀ μ ν, μ < ν → ∀ x, sheetG sh n (fun y => b y μ ν) μ ν x = tw (plane μ ν)) (U : X → Fin 4 → SUN 2) :
    ∑ x : X, unitCost tw (fun μ => lineG sh U μ (n μ) x) ≤
      ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), ((n μ : ℝ) * n ν) ^ 2 * ∑ x : X, cost (b x μ ν) (hol sh U x μ ν) := by
  have h1 : ∀ (x : X) (μ ν : Fin 4), μ < ν →
      cost (tw (plane μ ν)) (lineG sh U μ (n μ) x * lineG sh U ν (n ν) x * (lineG sh U μ (n μ) x)⁻¹ * (lineG sh U ν (n ν) x)⁻¹) ≤
      ((n μ : ℝ) * n ν) * ∑ j ∈ range (n ν), ∑ i ∈ range (n μ), cost (b (stp sh μ i (stp sh ν j x)) μ ν) (hol sh U (stp sh μ i (stp sh ν j x)) μ ν) :=
    fun x μ ν h => by
      have := sheet_sq hc hp U (fun y => b y μ ν) μ ν x
      rw [hsign μ ν h x] at this
      rw [unit_far]
      simp only [cost_far, ← sum_div]
      unfold offG at this
      linarith
  have h2 : ∀ μ ν : Fin 4, ∑ x : X, (((n μ : ℝ) * n ν) * ∑ j ∈ range (n ν), ∑ i ∈ range (n μ),
      cost (b (stp sh μ i (stp sh ν j x)) μ ν) (hol sh U (stp sh μ i (stp sh ν j x)) μ ν)) =
      ((n μ : ℝ) * n ν) ^ 2 * ∑ x : X, cost (b x μ ν) (hol sh U x μ ν) := fun μ ν => by
    rw [← mul_sum, sum_comm]
    have : ∀ j ∈ range (n ν), ∑ x : X, ∑ i ∈ range (n μ), cost (b (stp sh μ i (stp sh ν j x)) μ ν) (hol sh U (stp sh μ i (stp sh ν j x)) μ ν) =
        n μ * ∑ x : X, cost (b x μ ν) (hol sh U x μ ν) := fun j _ => by
      rw [sum_comm, sum_congr rfl fun i _ => sum_stp (fun y => cost (b y μ ν) (hol sh U y μ ν)) μ ν i j]; simp
    rw [sum_congr rfl this]; simp; ring
  calc ∑ x : X, unitCost tw (fun μ => lineG sh U μ (n μ) x)
      ≤ ∑ x : X, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), (((n μ : ℝ) * n ν) * ∑ j ∈ range (n ν), ∑ i ∈ range (n μ),
          cost (b (stp sh μ i (stp sh ν j x)) μ ν) (hol sh U (stp sh μ i (stp sh ν j x)) μ ν)) :=
        sum_le_sum fun x _ => sum_le_sum fun μ _ => sum_le_sum fun ν hν => h1 x μ ν (mem_filter.1 hν).2
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun ν _ => h2 μ ν

/-- **The clog floor on any lattice with four commuting shifts**: two crossed units of flux cost at least `2 |X| / P²`, where `P` bounds the
number of faces `n_μ n_ν` of every sheet. -/
theorem floor (hc : ∀ μ ν x, sh μ (sh ν x) = sh ν (sh μ x)) (hp : ∀ μ x, stp sh μ (n μ) x = x) (b : X → Fin 4 → Fin 4 → ZMod 2)
    (hsign : ∀ μ ν, μ < ν → ∀ x, sheetG sh n (fun y => b y μ ν) μ ν x = crossed (plane μ ν)) {P : ℝ}
    (hP : ∀ μ ν : Fin 4, μ < ν → (n μ : ℝ) * n ν ≤ P) (U : X → Fin 4 → SUN 2) :
    2 * (Fintype.card X : ℝ) ≤ P ^ 2 * actG sh U b := by
  have h1 : 2 * (Fintype.card X : ℝ) ≤ ∑ x : X, unitCost crossed (fun μ => lineG sh U μ (n μ) x) := by
    have := card_nsmul_le_sum univ (fun x : X => unitCost crossed (fun μ => lineG sh U μ (n μ) x)) 2 fun x _ => unit_two _
    rw [card_univ, nsmul_eq_mul] at this
    linarith
  refine h1.trans ((fold hc hp crossed b hsign U).trans ?_)
  unfold actG
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun μ _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun ν hν => mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => cost_nonneg _ _)
  exact pow_le_pow_left₀ (by positivity) (hP μ ν (mem_filter.1 hν).2) 2

end general

/-! ## Going round a circle once -/

theorem sum_mod_shift {M : Type*} [AddCommGroup M] (f : ℕ → M) (n c : ℕ) :
    ∑ i ∈ range n, f ((c + i) % n) = ∑ k ∈ range n, f k := by
  induction c with
  | zero =>
    refine sum_congr rfl fun i hi => ?_
    rw [zero_add, Nat.mod_eq_of_lt (mem_range.1 hi)]
  | succ c ih =>
    rw [← ih]
    have h := sum_range_succ (fun i => f ((c + i) % n)) n
    rw [sum_range_succ'] at h
    simp only [add_zero, Nat.add_mod_right] at h
    have e : ∀ i, (c + (i + 1)) % n = (c + 1 + i) % n := fun i => by rw [add_assoc, add_comm 1 i]
    simp only [e] at h
    exact add_right_cancel h

theorem one_hit {n : ℕ} (hn : n ≠ 0) : ∑ k ∈ range n, (if k + 1 = n then (1 : ZMod 2) else 0) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [sum_range_succ, sum_eq_zero fun k hk => if_neg (by have := mem_range.1 hk; omega)]
  simp

/-! ## The twisted box -/

section box

open RH.TwistedTorus RH.OneBox RH.ToricCode RH.TransferOperator

variable {t a l : ℕ}

theorem crd_lt (x : BX t a l) (μ : Fin 4) : crd x μ < side t a l μ := by
  fin_cases μ
  · exact x.1.isLt
  · exact x.2.1.isLt
  · exact x.2.2.1.isLt
  · exact x.2.2.2.isLt

theorem crd_stp (μ : Fin 4) (i : ℕ) (x : BX t a l) (ν : Fin 4) :
    crd (stp (shf t a l) μ i x) ν = if ν = μ then (crd x μ + i) % side t a l μ else crd x ν := by
  induction i generalizing x with
  | zero =>
    simp only [stp, Function.iterate_zero, id, add_zero]
    split_ifs with h
    · subst h; exact (Nat.mod_eq_of_lt (crd_lt x ν)).symm
    · rfl
  | succ i ih =>
    have e : stp (shf t a l) μ (i + 1) x = shf t a l μ (stp (shf t a l) μ i x) := by
      unfold stp; rw [Function.iterate_succ_apply']
    rw [e]
    by_cases h : ν = μ
    · subst h
      rw [if_pos rfl]
      have hi := ih x
      rw [if_pos rfl] at hi
      have hl := crd_lt (stp (shf t a l) ν i x) ν
      by_cases hw : wall ν (stp (shf t a l) ν i x)
      · rw [crd_on hw, Function.update_self]
        unfold wall at hw
        rw [← add_assoc, ← Nat.mod_add_mod, ← hi, hw, Nat.mod_self]
      · rw [crd_off hw, Function.update_self]
        unfold wall at hw
        rw [← add_assoc, ← Nat.mod_add_mod, ← hi, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h, crd_ne h, ih x, if_neg h]

theorem crd_inj {x y : BX t a l} [NeZero t] [NeZero a] [NeZero l] (h : crd x = crd y) : x = y := by
  rw [← walk_crd x, ← walk_crd y, h]

theorem stp_round [NeZero t] [NeZero a] [NeZero l] (μ : Fin 4) (x : BX t a l) : stp (shf t a l) μ (side t a l μ) x = x := by
  refine crd_inj (funext fun ν => ?_)
  rw [crd_stp]
  split_ifs with h
  · subst h; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (crd_lt x ν)]
  · rfl

/-- The two units of twist as bits: one on the faces of the plane `(0, 1)` at the corner of its walls, one on those of `(2, 3)`. -/
def bitB (x : BX t a l) (μ ν : Fin 4) : ZMod 2 :=
  if (((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ wall 0 x ∧ wall 1 x) ∨ (((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) ∧ wall 2 x ∧ wall 3 x) then 1 else 0

theorem negOne_eq : RH.OneBox.negOne = YMIRBasin.ConcreteHaar.negOne := Subtype.ext rfl

theorem sB_cs (x : BX t a l) (μ ν : Fin 4) : sB x μ ν = cs (bitB x μ ν) := by
  unfold sB sW s01 bitB
  by_cases h1 : ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ wall 0 x ∧ wall 1 x
  · have h2 : ¬ (((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) ∧ wall 2 x ∧ wall 3 x) := by
      rintro ⟨h | h, -⟩ <;> rcases h1.1 with h' | h' <;> exact absurd (h.1.symm.trans h'.1) (by decide)
    rw [if_pos h1, if_neg h2, if_pos (Or.inl h1), one_mul, cs_one, negOne_eq]
  · by_cases h2 : ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) ∧ wall 2 x ∧ wall 3 x
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), mul_one, cs_one, negOne_eq]
    · rw [if_neg h1, if_neg h2, if_neg (by tauto), mul_one, cs_zero]

theorem plaq_cs (s : ZMod 2) (P : SUN 2) : plaq 2 (cs s * P) = cost s P := by
  show 1 - rtr (cs s * P) / ((2 : ℕ) : ℝ) = _
  rw [rtr_cs_mul]; unfold cost; push_cast; ring

/-- The action of the box with both units of twist is the action with the bits. -/
theorem sigAct_eq (U : Lk (BX t a l)) : sigAct (fun μ => shf t a l μ) sB U = actG (shf t a l) U bitB := by
  unfold sigAct actG
  refine sum_congr rfl fun x _ => sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  rw [sB_cs, plaq_cs]; rfl

variable [NeZero t] [NeZero a] [NeZero l]

theorem wall_count (μ : Fin 4) (z : BX t a l) :
    ∑ i ∈ range (side t a l μ), (if wall μ (stp (shf t a l) μ i z) then (1 : ZMod 2) else 0) = 1 := by
  unfold wall
  simp only [crd_stp, if_true]
  rw [sum_mod_shift (fun k => if k + 1 = side t a l μ then (1 : ZMod 2) else 0)]
  refine one_hit ?_
  fin_cases μ <;> simp [side, NeZero.ne]

theorem sheet_pair (μ ν : Fin 4) (h : μ ≠ ν) (x : BX t a l) :
    sheetG (shf t a l) (side t a l) (fun y => if wall μ y ∧ wall ν y then (1 : ZMod 2) else 0) μ ν x = 1 := by
  unfold sheetG
  have e : ∀ i j, wall μ (stp (shf t a l) μ i (stp (shf t a l) ν j x)) ∧ wall ν (stp (shf t a l) μ i (stp (shf t a l) ν j x)) ↔
      wall μ (stp (shf t a l) μ i x) ∧ wall ν (stp (shf t a l) ν j x) := fun i j => by
    unfold wall
    simp [crd_stp, h, Ne.symm h]
  simp only [e]
  have w1 := wall_count μ x
  have h2 : ∀ j, ∑ i ∈ range (side t a l μ), (if wall μ (stp (shf t a l) μ i x) ∧ wall ν (stp (shf t a l) ν j x) then (1 : ZMod 2) else 0) =
      if wall ν (stp (shf t a l) ν j x) then 1 else 0 := fun j => by
    by_cases hB : wall ν (stp (shf t a l) ν j x) <;> simp [hB, w1]
  simp only [h2]
  exact wall_count ν x

/-- Every sheet of the box has the sign of its plane: one unit in `(0, 1)`, one in `(2, 3)`, none in the others. -/
theorem box_sign (μ ν : Fin 4) (h : μ < ν) (x : BX t a l) :
    sheetG (shf t a l) (side t a l) (fun y => bitB y μ ν) μ ν x = crossed (plane μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp at h
  · have := sheet_pair (t := t) (a := a) (l := l) 0 1 (by decide) x
    simpa [bitB, crossed, plane] using this
  · simp [sheetG, bitB, crossed, plane]
  · simp [sheetG, bitB, crossed, plane]
  · simp [sheetG, bitB, crossed, plane]
  · simp [sheetG, bitB, crossed, plane]
  · have := sheet_pair (t := t) (a := a) (l := l) 2 3 (by decide) x
    simpa [bitB, crossed, plane] using this

/-- The largest number of faces of a sheet of the box. -/
def prodMax (t a l : ℕ) : ℕ := max (max (t * a) (t * l)) (max (a * l) (l * l))

theorem side_le_prodMax (μ ν : Fin 4) (h : μ < ν) : (side t a l μ : ℝ) * side t a l ν ≤ prodMax t a l := by
  rw [← Nat.cast_mul, Nat.cast_le]
  fin_cases μ <;> fin_cases ν <;> simp at h <;> simp [side, prodMax, le_max_iff]

/-- **The action floor of the box with both units of twist**: every field costs at least `2 t a l² / P²`, `P` the largest product of two sides. -/
theorem box_action_floor (U : Lk (BX t a l)) :
    2 * ((t * a * l * l : ℕ) : ℝ) / (prodMax t a l : ℝ) ^ 2 ≤ sigAct (fun μ => shf t a l μ) sB U := by
  have hP : (0 : ℝ) < prodMax t a l := by
    have : 0 < t * a := Nat.mul_pos (NeZero.pos t) (NeZero.pos a)
    exact_mod_cast lt_of_lt_of_le this (le_trans (le_max_left _ _) (le_max_left _ _))
  have h := floor (fun μ ν x => shf_comm μ ν x) (stp_round (t := t) (a := a) (l := l)) bitB box_sign side_le_prodMax U
  rw [sigAct_eq, div_le_iff₀ (by positivity)]
  have hc : (Fintype.card (BX t a l) : ℝ) = ((t * a * l * l : ℕ) : ℝ) := by
    simp [BX, Fintype.card_prod, mul_assoc]
  rw [hc] at h
  linarith

/-- **The tunnelling amplitude, explicit**: `Z1 ≤ exp(−β · 2 t a l² / P²)`. -/
theorem Z1_explicit {β : ℝ} (hβ : 0 ≤ β) : Z1 l β t a ≤ exp (-(β * (2 * ((t * a * l * l : ℕ) : ℝ) / (prodMax t a l : ℝ) ^ 2))) := by
  set δ := 2 * ((t * a * l * l : ℕ) : ℝ) / (prodMax t a l : ℝ) ^ 2
  set f : Lk (BX t a l) → ℝ := sigAct (fun μ => shf t a l μ) sB with hf
  have hi : MeasureTheory.Integrable (fun U => exp (-(β * f U))) (lkHaar (BX t a l)) := by
    refine compact_integrable ?_
    have hc : Continuous f := by
      unfold f sigAct plaq4
      refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
      exact (continuous_plaq 2).comp (by fun_prop)
    fun_prop
  have h := MeasureTheory.integral_mono hi (MeasureTheory.integrable_const (exp (-(β * δ)))) fun U =>
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (box_action_floor U) hβ))
  rw [show Z1 l β t a = ∫ U, exp (-(β * f U)) ∂lkHaar (BX t a l) from rfl]
  simpa using h

/-- On the cube, `2`, as in `RH.Clog.clog_floor`. -/
theorem cube_floor (U : Lk (BX l l l)) : 2 ≤ sigAct (fun μ => shf l l l μ) sB U := by
  have h := box_action_floor (t := l) (a := l) (l := l) U
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have e : prodMax l l l = l * l := by simp [prodMax]
  rw [e] at h
  have : 2 * ((l * l * l * l : ℕ) : ℝ) / ((l * l : ℕ) : ℝ) ^ 2 = 2 := by
    push_cast; field_simp
  linarith

end box

end RH.ClogBox
