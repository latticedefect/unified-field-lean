import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# A form is a sum over pairings

A reading `F` takes, for each of `m` directions, a vector `x i`, and for each two of them a value `y i j = −y j i`. It is a **form** when it does not matter whether the `m` directions are first combined out of `m + 1` and then read, or read and then combined: in `v` it is alternating and linear in each place.

* `RowLin`: linear in all that belongs to one direction together. **`Form.row`**: a form has it. `Form.perm`: a form changes sign with the order.
* `cutX`, `cutY`: for a pairing `π` (a map with `π ∘ π = id`), keep the vector of a direction that is alone and the value of two that are paired.
* **`sum_pairings`**: `F (x, y) = ∑_π F (cut_π (x, y))`, over all pairings. There is no polynomial in the hypothesis, and here it is: each pair reads one `y`, each direction alone one `x`.

**In plain words.** What a form says of `m` directions is the sum over all ways to marry some of them: each couple brings its curvature, each single its own direction. So with `m` directions there is room for at most `m/2` curvatures.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset

variable {m : ℕ} {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

/-- A reading of `m` directions. -/
abbrev Reading (m : ℕ) (U W : Type*) := (Fin m → U) → (Fin m → Fin m → W) → ℝ

/-- The vectors along combined directions. -/
def pullX (e : Fin (m + 1) → U) (v : Fin m → Fin (m + 1) → ℝ) : Fin m → U := fun i => ∑ q, v i q • e q

/-- The values along combined directions. -/
def pullY (Ω : Fin (m + 1) → Fin (m + 1) → W) (v : Fin m → Fin (m + 1) → ℝ) : Fin m → Fin m → W := fun i j => ∑ q, ∑ r, (v i q * v j r) • Ω q r

/-- **The reading is a form.** -/
def Form (F : Reading m U W) : Prop := ∀ (e : Fin (m + 1) → U) (Ω : Fin (m + 1) → Fin (m + 1) → W), (∀ i j, Ω j i = -Ω i j) →
  ∃ A : (Fin (m + 1) → ℝ) [⋀^Fin m]→ₗ[ℝ] ℝ, ∀ v, F (pullX e v) (pullY Ω v) = A v

/-- Values that change sign with the order. -/
def Skew (y : Fin m → Fin m → W) : Prop := ∀ i j, y j i = -y i j

theorem zero_of_neg {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V} (h : v = -v) : v = 0 := by
  have : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel v
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

theorem Skew.diag {y : Fin m → Fin m → W} (h : Skew y) (i : Fin m) : y i i = 0 := zero_of_neg (h i i)

/-- The values with the row `i` put in place. -/
def setY (y : Fin m → Fin m → W) (i : Fin m) (u : Fin m → W) : Fin m → Fin m → W := fun j k => if j = i then (if k = i then 0 else u k) else if k = i then -u j else y j k

theorem setY_skew {y : Fin m → Fin m → W} (h : Skew y) (i : Fin m) (u : Fin m → W) : Skew (setY y i u) := fun j k => by
  unfold setY; by_cases h1 : j = i <;> by_cases h2 : k = i <;> simp [h1, h2, h j k]

theorem setY_self {y : Fin m → Fin m → W} (h : Skew y) (i : Fin m) : setY y i (y i) = y := by
  funext j k; unfold setY; by_cases h1 : j = i <;> by_cases h2 : k = i
  · subst h1; subst h2; simp [h.diag]
  · subst h1; simp [h2]
  · subst h2; simp [h1, h k j]
  · simp [h1, h2]

/-- **Linear in all that belongs to one direction.** -/
def RowLin (F : Reading m U W) : Prop := ∀ x y, Skew y → ∀ (i : Fin m) (p q : U) (u w : Fin m → W) (s t : ℝ),
  F (Function.update x i (s • p + t • q)) (setY y i (s • u + t • w)) = s * F (Function.update x i p) (setY y i u) + t * F (Function.update x i q) (setY y i w)

/-- The direction `q`. -/
def one (q : Fin (m + 1)) : Fin (m + 1) → ℝ := Pi.single q 1

theorem sum_one (e : Fin (m + 1) → U) (q : Fin (m + 1)) : ∑ r, one q r • e r = e q := by
  simp [one, Pi.single_apply, ite_smul]

/-- A skew table on one direction twice. -/
theorem twice_zero {Ω : Fin (m + 1) → Fin (m + 1) → W} (h : ∀ i j, Ω j i = -Ω i j) (c : Fin (m + 1) → ℝ) : ∑ q, ∑ r, (c q * c r) • Ω q r = 0 := by
  refine zero_of_neg ?_
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]; refine sum_congr rfl fun q _ => ?_
  rw [← sum_neg_distrib]; exact sum_congr rfl fun r _ => by rw [h q r, smul_neg, mul_comm]

/-- **A form is linear in each row.** One more direction than the form has places is enough to see it. -/
theorem Form.row {F : Reading m U W} (hF : Form F) : RowLin F := fun x y hy i p q u w s t => by
  let e : Fin (m + 1) → U := Fin.cons q (Function.update x i p)
  let Ω : Fin (m + 1) → Fin (m + 1) → W := Fin.cons (Fin.cons 0 fun j => if j = i then 0 else w j) fun j => Fin.cons (if j = i then 0 else -w j) (setY y i u j)
  have hΩ : ∀ a b, Ω b a = -Ω a b := fun a b => by
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · simp [Ω]
    · simp only [Ω, Fin.cons_zero, Fin.cons_succ]; split_ifs <;> simp
    · simp only [Ω, Fin.cons_zero, Fin.cons_succ]; split_ifs <;> simp
    · simp only [Ω, Fin.cons_succ]; exact setY_skew hy i u a b
  obtain ⟨A, hA⟩ := hF e Ω hΩ
  let v : Fin m → Fin (m + 1) → ℝ := fun j => one j.succ
  have X : ∀ c, pullX e (Function.update v i c) = Function.update x i (∑ r, c r • e r) := fun c => by
    funext j; by_cases h : j = i
    · subst h; simp [pullX]
    · simp only [pullX, Function.update_of_ne h, v, sum_one]; simp [e, h]
  have Y : ∀ c, pullY Ω (Function.update v i c) = setY y i fun k => ∑ r, c r • Ω r k.succ := fun c => by
    have g : ∀ (f : Fin (m + 1) → ℝ) (k : Fin m), ∑ a, ∑ b, (f a * one k.succ b) • Ω a b = ∑ a, f a • Ω a k.succ := fun f k =>
      sum_congr rfl fun a _ => by simp only [mul_smul, ← smul_sum, sum_one]
    funext j k; by_cases h1 : j = i <;> by_cases h2 : k = i
    · subst h1; subst h2; simp only [pullY, Function.update_self, twice_zero hΩ]; simp [setY]
    · subst h1; simp only [pullY, Function.update_self, Function.update_of_ne h2, v, g]; simp [setY, h2]
    · subst h2
      simp only [pullY, Function.update_self, Function.update_of_ne h1, v]
      rw [sum_comm]
      have : ∀ a b, (one j.succ b * c a) • Ω b a = -((c a * one j.succ b) • Ω a b) := fun a b => by rw [hΩ a b, smul_neg, mul_comm]
      simp only [this, sum_neg_distrib, g]; simp [setY, h1]
    · simp only [pullY, Function.update_of_ne h1, Function.update_of_ne h2, v, g, sum_one (fun a => Ω a k.succ)]; simp [setY, h1, h2, Ω]
  have val : ∀ c, F (Function.update x i (∑ r, c r • e r)) (setY y i fun k => ∑ r, c r • Ω r k.succ) = A (Function.update v i c) := fun c => by rw [← hA, X, Y]
  have cong : ∀ u u' : Fin m → W, (∀ k, k ≠ i → u k = u' k) → setY y i u = setY y i u' := fun u u' h => by
    funext j k; unfold setY; by_cases h1 : j = i <;> by_cases h2 : k = i <;> simp [h1, h2, h]
  have v1 := val (one i.succ)
  have v0 := val (one 0)
  have vs := val (s • one i.succ + t • one 0)
  simp only [sum_one e, sum_one (fun a => Ω a _)] at v1 v0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, sum_add_distrib, ← smul_sum, sum_one e, sum_one (fun a => Ω a _)] at vs
  rw [A.map_update_add, A.map_update_smul, A.map_update_smul, ← v1, ← v0] at vs
  have e1 : e i.succ = p := by simp [e]
  have e0 : e 0 = q := rfl
  have c1 : setY y i (fun k => Ω i.succ k.succ) = setY y i u := cong _ _ fun k hk => by simp [Ω, setY, hk]
  have c0 : setY y i (fun k => Ω 0 k.succ) = setY y i w := cong _ _ fun k hk => by simp [Ω, hk]
  have cs : setY y i (fun k => s • Ω i.succ k.succ + t • Ω 0 k.succ) = setY y i (s • u + t • w) := cong _ _ fun k hk => by simp [Ω, setY, hk]
  rw [e1, e0, c1, c0, cs] at vs
  exact vs

/-- **A form changes sign with the order of the directions.** -/
theorem Form.perm {F : Reading m U W} (hF : Form F) (x : Fin m → U) {y : Fin m → Fin m → W} (hy : Skew y) (σ : Equiv.Perm (Fin m)) :
    F (fun i => x (σ i)) (fun i j => y (σ i) (σ j)) = (Equiv.Perm.sign σ : ℤ) * F x y := by
  let e : Fin (m + 1) → U := Fin.cons 0 x
  let Ω : Fin (m + 1) → Fin (m + 1) → W := Fin.cons 0 fun j => Fin.cons 0 (y j)
  have hΩ : ∀ a b, Ω b a = -Ω a b := fun a b => by
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> simp [Ω]
    exact hy a b
  obtain ⟨A, hA⟩ := hF e Ω hΩ
  have val : ∀ τ : Fin m → Fin m, F (fun i => x (τ i)) (fun i j => y (τ i) (τ j)) = A fun i => one (τ i).succ := fun τ => by
    rw [← hA]; congr 1
    · funext i; simp only [pullX, sum_one]; rfl
    · funext i j
      simp only [pullY, mul_smul, ← smul_sum, sum_one (fun b => Ω _ b), sum_one (fun a => Ω a _)]; rfl
  have v1 := val id
  simp only [id] at v1
  rw [val σ, v1, show (fun i => one (σ i).succ) = (fun i : Fin m => (one i.succ : Fin (m + 1) → ℝ)) ∘ σ from rfl, A.map_perm, Units.smul_def, zsmul_eq_mul]

/-! ## The sum over pairings -/

/-- The vectors of the directions that are alone. -/
def cutX (π : Fin m → Fin m) (x : Fin m → U) : Fin m → U := fun l => if π l = l then x l else 0

/-- The values of the pairs. -/
def cutY (π : Fin m → Fin m) (y : Fin m → Fin m → W) : Fin m → Fin m → W := fun l k => if π l = k ∧ l ≠ k then y l k else 0

/-- The pairings of `m` directions. -/
def pairings (m : ℕ) : Finset (Fin m → Fin m) := univ.filter fun π => ∀ l, π (π l) = l

theorem mem_pairings {π : Fin m → Fin m} : π ∈ pairings m ↔ ∀ l, π (π l) = l := by simp [pairings]

theorem cutY_skew {π : Fin m → Fin m} (h : ∀ l, π (π l) = l) {y : Fin m → Fin m → W} (hy : Skew y) : Skew (cutY π y) := fun i j => by
  have e : (π j = i ∧ j ≠ i) ↔ (π i = j ∧ i ≠ j) := ⟨fun ⟨a, b⟩ => ⟨by rw [← a, h], b.symm⟩, fun ⟨a, b⟩ => ⟨by rw [← a, h], b.symm⟩⟩
  unfold cutY; by_cases h1 : π i = j ∧ i ≠ j
  · rw [if_pos h1, if_pos (e.2 h1), hy]
  · rw [if_neg h1, if_neg (mt e.1 h1), neg_zero]

section Sum

variable {F : Reading m U W} (hF : RowLin F)
include hF

/-- A direction with nothing on it. -/
theorem RowLin.zero (x : Fin m → U) {y : Fin m → Fin m → W} (hy : Skew y) (i : Fin m) : F (Function.update x i 0) (setY y i 0) = 0 := by
  have := hF x y hy i 0 0 0 0 0 0
  simpa using this

/-- The row as a linear map. -/
def rowMap (x : Fin m → U) {y : Fin m → Fin m → W} (hy : Skew y) (i : Fin m) : (U × (Fin m → W)) →ₗ[ℝ] ℝ where
  toFun z := F (Function.update x i z.1) (setY y i z.2)
  map_add' z z' := by have := hF x y hy i z.1 z'.1 z.2 z'.2 1 1; simpa using this
  map_smul' t z := by have := hF x y hy i z.1 0 z.2 0 t 0; simpa using this

/-- The data after `i` is left alone (`j = i`) or married to `j`. -/
def joinX (x : Fin m → U) (i j : Fin m) : Fin m → U := fun l => if l = i ∨ l = j then (if i = j then x l else 0) else x l
def joinY (y : Fin m → Fin m → W) (i j : Fin m) : Fin m → Fin m → W := fun l k => if (l = i ∧ k = j) ∨ (l = j ∧ k = i) then y l k else if l = i ∨ l = j ∨ k = i ∨ k = j then 0 else y l k

omit hF in
theorem joinY_skew {y : Fin m → Fin m → W} (hy : Skew y) (i j : Fin m) : Skew (joinY y i j) := fun l k => by
  have e1 : ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) ↔ ((l = i ∧ k = j) ∨ (l = j ∧ k = i)) := by tauto
  have e2 : (k = i ∨ k = j ∨ l = i ∨ l = j) ↔ (l = i ∨ l = j ∨ k = i ∨ k = j) := by tauto
  unfold joinY
  simp only [e1, e2]; split_ifs
  · exact hy l k
  · simp
  · exact hy l k

omit hF in
theorem join_aux1 (y : Fin m → Fin m → W) {i j : Fin m} (hj : j ≠ i) (u : Fin m → W) :
    setY (setY (setY y i (Pi.single j (y i j))) j (Function.update u i 0)) i 0 = setY (setY y i (Pi.single j (y i j))) j (Function.update u i 0) := by
  funext l k; unfold setY
  by_cases h1 : l = i <;> by_cases h2 : k = i <;> by_cases h3 : l = j <;> by_cases h4 : k = j <;> simp_all

omit hF in
theorem join_aux2 {y : Fin m → Fin m → W} {i j : Fin m} (hj : j ≠ i) (h : y j i = -y i j) :
    setY (setY y i (Pi.single j (y i j))) j (Pi.single i (setY y i (Pi.single j (y i j)) j i)) = joinY y i j := by
  have hj' := Ne.symm hj
  funext l k; unfold setY joinY
  by_cases h1 : l = i <;> by_cases h2 : k = i <;> by_cases h3 : l = j <;> by_cases h4 : k = j <;> simp_all

omit hF in
theorem join_aux3 (x : Fin m → U) {i j : Fin m} (hj : j ≠ i) : Function.update (Function.update x i 0) j 0 = joinX x i j := by
  have hj' := Ne.symm hj
  funext l; by_cases h1 : l = i <;> by_cases h2 : l = j <;> simp_all [joinX]

/-- **One direction**: it is alone, or it has a partner. -/
theorem RowLin.split (x : Fin m → U) {y : Fin m → Fin m → W} (hy : Skew y) (i : Fin m) : F x y = ∑ j, F (joinX x i j) (joinY y i j) := by
  have e0 : F x y = rowMap hF x hy i (x i, y i) := by show _ = F _ _; rw [Function.update_eq_self, setY_self hy]
  have e1 : ((x i, y i) : U × (Fin m → W)) = ∑ j, if j = i then (x i, 0) else (0, Pi.single j (y i j)) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), if_pos rfl]
    have : ∑ j ∈ univ.erase i, (if j = i then (x i, 0) else (0, Pi.single j (y i j)) : U × (Fin m → W)) = ∑ j, (0, Pi.single j (y i j)) := by
      rw [← Finset.add_sum_erase univ (fun j => ((0, Pi.single j (y i j)) : U × (Fin m → W))) (mem_univ i), hy.diag, Pi.single_zero]
      simp only [Prod.mk_zero_zero, zero_add]
      exact sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)
    rw [this]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.snd_sum, zero_add]; exact (Finset.univ_sum_single (y i)).symm
  rw [e0, e1, map_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [if_pos rfl]; show F _ _ = _
    congr 1
    · funext l; by_cases h : l = j
      · subst h; simp [joinX]
      · simp [joinX, h]
    · funext l k; unfold setY joinY; by_cases h1 : l = j <;> by_cases h2 : k = j
      · subst h1; subst h2; simp [hy.diag]
      all_goals simp [h1, h2]
  · rw [if_neg hj]
    show F (Function.update x i 0) (setY y i (Pi.single j (y i j))) = _
    -- now the row of `j`
    obtain ⟨y', hy'⟩ : ∃ y', y' = setY y i (Pi.single j (y i j)) := ⟨_, rfl⟩
    have sk : Skew y' := by rw [hy']; exact setY_skew hy i _
    rw [← hy']
    have f0 : F (Function.update x i 0) y' = rowMap hF (Function.update x i 0) sk j (Function.update x i 0 j, y' j) := by show _ = F _ _; rw [Function.update_eq_self, setY_self sk]
    have f1 : ((Function.update x i 0 j, y' j) : U × (Fin m → W)) = (0, Pi.single i (y' j i)) + (x j, Function.update (y' j) i 0) := by
      refine Prod.ext ?_ ?_
      · simp [Function.update_of_ne hj]
      · funext k; by_cases h : k = i
        · subst h; simp
        · simp [h]
    rw [f0, f1, map_add]
    have f2 : rowMap hF (Function.update x i 0) sk j (x j, Function.update (y' j) i 0) = 0 := by
      show F _ _ = 0
      have := hF.zero (Function.update (Function.update x i 0) j (x j)) (setY_skew sk j (Function.update (y' j) i 0)) i
      rw [← this, hy', join_aux1 y hj]; congr 1
      funext l; by_cases h : l = i
      · subst h; simp [Ne.symm hj]
      · simp [h]
    rw [f2, add_zero]
    show F _ _ = _
    rw [join_aux3 x hj, hy', join_aux2 hj (hy i j)]

/-- Nothing on a direction, read off. -/
theorem RowLin.zero' {x : Fin m → U} {y : Fin m → Fin m → W} (hy : Skew y) {i : Fin m} (hx : x i = 0) (h : ∀ k, y i k = 0) : F x y = 0 := by
  have := hF.zero x hy i
  rwa [← hx, Function.update_eq_self, show (0 : Fin m → W) = y i from (funext h).symm, setY_self hy] at this

/-- The pairing `ρ` with `i` and `j` married. -/
def marry (ρ : Fin m → Fin m) (i j l : Fin m) : Fin m := if l = i then j else if l = j then i else ρ l

theorem sum_pairings_aux : ∀ (N : ℕ) (S : Finset (Fin m)), S.card = N → ∀ ρ : Fin m → Fin m, (∀ l, ρ (ρ l) = l) → (∀ l ∈ S, ρ l = l) → ∀ (x : Fin m → U) (y : Fin m → Fin m → W), Skew y →
    (∀ l ∉ S, (ρ l ≠ l → x l = 0) ∧ ∀ k, ¬(ρ l = k ∧ l ≠ k) → y l k = 0) →
    F x y = ∑ π ∈ (pairings m).filter (fun π => ∀ l ∉ S, π l = ρ l), F (cutX π x) (cutY π y) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS ρ hρ hfix x y hy hD
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have : (pairings m).filter (fun π => ∀ l ∉ (∅ : Finset (Fin m)), π l = ρ l) = {ρ} := by
      ext π; simp only [mem_filter, mem_pairings, mem_singleton, notMem_empty, not_false_eq_true, true_implies]
      exact ⟨fun h => funext h.2, fun h => by subst h; exact ⟨hρ, fun _ => rfl⟩⟩
    rw [this, sum_singleton]
    congr 1
    · funext l; unfold cutX; split_ifs with h
      · rfl
      · exact (hD l (notMem_empty l)).1 h
    · funext l k; unfold cutY; split_ifs with h
      · rfl
      · exact (hD l (notMem_empty l)).2 k h
  rw [hF.split x hy i, ← Finset.sum_fiberwise _ (fun f : Fin m → Fin m => f i)]
  refine sum_congr rfl fun j _ => ?_
  have out : ∀ l ∉ S, ρ l ∉ S := fun l hl h => hl (by have := hfix _ h; rw [hρ] at this; rw [this]; exact h)
  by_cases hj : j ∈ S
  · have hpi := hfix i hi
    have hpj := hfix j hj
    have hm : ∀ l, marry ρ i j (marry ρ i j l) = l := fun l => by
      have a1 : ρ l = i → l = i := fun h => by rw [← hρ l, h, hpi]
      have a2 : ρ l = j → l = j := fun h => by rw [← hρ l, h, hpj]
      unfold marry
      by_cases h1 : l = i
      · subst h1; by_cases h : j = l <;> simp [h]
      · by_cases h2 : l = j
        · subst h2; simp [h1]
        · simp [h1, h2, mt a1 h1, mt a2 h2, hρ]
    have hS' : ((S.erase i).erase j).card < N := by
      rw [← hS]; exact lt_of_le_of_lt (card_erase_le) (card_erase_lt_of_mem hi)
    have mS : ∀ l, l ∉ (S.erase i).erase j ↔ l = i ∨ l = j ∨ l ∉ S := fun l => by simp only [mem_erase]; tauto
    rw [ih _ hS' _ rfl (marry ρ i j) hm (fun l hl => ?_) (joinX x i j) (joinY y i j) (joinY_skew hy i j) (fun l hl => ?_)]
    · have : ((pairings m).filter (fun π => ∀ l ∉ S, π l = ρ l)).filter (fun π => π i = j) = (pairings m).filter (fun π => ∀ l ∉ (S.erase i).erase j, π l = marry ρ i j l) := by
        ext π; simp only [mem_filter, mem_pairings, mS]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun l hl => ?_⟩
          unfold marry
          by_cases e1 : l = i
          · rw [if_pos e1, e1, h3]
          · rw [if_neg e1]; by_cases e2 : l = j
            · rw [if_pos e2, e2, ← h3, h1]
            · rw [if_neg e2]; exact h2 l (hl.resolve_left e1 |>.resolve_left e2)
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, fun l hl => ?_⟩, ?_⟩
          · rw [h2 l (Or.inr (Or.inr hl))]; unfold marry
            rw [if_neg (show ¬l = i from fun e => hl (e ▸ hi)), if_neg (show ¬l = j from fun e => hl (e ▸ hj))]
          · rw [h2 i (Or.inl rfl)]; simp [marry]
      rw [this]
      refine sum_congr rfl fun π hπ => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hπ
      rw [mem_pairings] at h1
      have qi : π i = j := by rw [h2 i ((mS i).2 (Or.inl rfl))]; simp [marry]
      have qj : π j = i := by rw [← qi, h1]
      congr 1
      · funext l; unfold cutX joinX
        by_cases h : π l = l
        · rw [if_pos h, if_pos h]
          by_cases e : l = i ∨ l = j
          · have : i = j := by rcases e with rfl | rfl
                               · rw [← qi, h]
                               · rw [← qj, h]
            rw [if_pos e, if_pos this]
          · rw [if_neg e]
        · rw [if_neg h, if_neg h]
      · funext l k; unfold cutY joinY
        by_cases h : π l = k ∧ l ≠ k
        · rw [if_pos h, if_pos h]
          by_cases e : (l = i ∧ k = j) ∨ (l = j ∧ k = i)
          · rw [if_pos e]
          · rw [if_neg e, if_neg]
            rintro (e1 | e1 | e1 | e1)
            · exact e (Or.inl ⟨e1, by rw [← h.1, e1, qi]⟩)
            · exact e (Or.inr ⟨e1, by rw [← h.1, e1, qj]⟩)
            · exact e (Or.inr ⟨by rw [← h1 l, h.1, e1, qi], e1⟩)
            · exact e (Or.inl ⟨by rw [← h1 l, h.1, e1, qj], e1⟩)
        · rw [if_neg h, if_neg h]
    · simp only [mem_erase] at hl
      unfold marry; rw [if_neg hl.2.1, if_neg hl.1]; exact hfix l hl.2.2
    · rw [mS] at hl
      constructor
      · intro h; unfold joinX
        by_cases e : l = i ∨ l = j
        · rw [if_pos e, if_neg]; rintro rfl
          exact h (by rcases e with rfl | rfl <;> simp [marry])
        · rw [if_neg e]; push Not at e
          refine (hD l (hl.resolve_left e.1 |>.resolve_left e.2)).1 ?_
          unfold marry at h; rwa [if_neg e.1, if_neg e.2] at h
      · intro k h; unfold joinY
        by_cases e : (l = i ∧ k = j) ∨ (l = j ∧ k = i)
        · rw [if_pos e]
          have : l = k := by
            by_contra hlk; refine h ⟨?_, hlk⟩
            unfold marry
            rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · rw [if_pos e1, e2]
            · rw [if_neg fun e' => hlk (e'.trans e2.symm), if_pos e1, e2]
          rw [this]; exact hy.diag k
        · rw [if_neg e]
          by_cases e' : l = i ∨ l = j ∨ k = i ∨ k = j
          · rw [if_pos e']
          · rw [if_neg e']; push Not at e'
            refine (hD l (hl.resolve_left e'.1 |>.resolve_left e'.2.1)).2 k ?_
            unfold marry at h; rwa [if_neg e'.1, if_neg e'.2.1] at h
  · have hij : j ≠ i := fun e => hj (e ▸ hi)
    have yz : y i j = 0 := by
      rw [hy j i]
      rw [(hD j hj).2 i, neg_zero]
      rintro ⟨h, -⟩; exact out j hj (h ▸ hi)
    rw [hF.zero' (joinY_skew hy i j) (i := i) (by simp [joinX, Ne.symm hij]) fun k => ?_]
    · refine (sum_eq_zero fun π hπ => ?_).symm
      exfalso
      obtain ⟨h1, h2⟩ := mem_filter.1 hπ
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      rw [mem_pairings] at h3
      have := h4 j hj
      rw [← h2, h3] at this
      exact out j hj (by rw [← h2, ← this]; exact hi)
    · unfold joinY; by_cases h : k = j
      · subst h; simp [yz]
      · simp [h, Ne.symm hij]

/-- **The sum over pairings.** -/
theorem sum_pairings (x : Fin m → U) {y : Fin m → Fin m → W} (hy : Skew y) : F x y = ∑ π ∈ pairings m, F (cutX π x) (cutY π y) := by
  have := sum_pairings_aux hF m univ (by simp) id (fun _ => rfl) (fun _ _ => rfl) x y hy (fun l hl => absurd (mem_univ l) hl)
  rw [this]; congr 1
  exact filter_true_of_mem fun π _ l hl => absurd (mem_univ l) hl

end Sum

end RH.TorsionForms
