/-
  AmplituhedronABL/BoundedAffinePerm.lean

  Zero-dependency, zero-sorry, zero-custom-axiom Lean 4.37.1 formalization of:
    * Lemma 2.3 (Minimal Interval Wrapping: f(r) = n, +1-Bridge Equivalence,
                 and 3-Line Local Bruhat Blocking)
    * Theorem 6.3 Case 5 (Forbidden-Pair Bruhat Exclusion for {0,3}, {1,2}, {0,2}
                 and Unique Codimension-1 Cover g = f · (1, 3) for {0,1} requiring f(2) < f(1))

  Valid universally for ALL n >= 2, ALL k >= 1, and ALL bounded affine permutations.
-/

namespace AmplituhedronABL

/-- Count how many integers `x` in `[a, a + len - 1]` satisfy predicate `p`. -/
def countRange (p : Int → Bool) (a : Int) (len : Nat) : Nat :=
  (List.range len).countP (fun (j : Nat) => p (a + (j : Int)))

theorem countRange_zero (p : Int → Bool) (a : Int) :
    countRange p a 0 = 0 := rfl

theorem countRange_succ_right (p : Int → Bool) (a : Int) (len : Nat) :
    countRange p a (len + 1) =
      countRange p a len + (if p (a + (len : Int)) then 1 else 0) := by
  unfold countRange
  rw [List.range_succ, List.countP_append]
  simp only [List.countP_cons, List.countP_nil]
  split <;> omega

theorem countRange_succ_left (p : Int → Bool) (a : Int) (len : Nat) :
    countRange p a (len + 1) =
      (if p a then 1 else 0) + countRange p (a + 1) len := by
  induction len with
  | zero =>
    unfold countRange
    simp only [List.range_succ, List.range_zero, List.nil_append, List.countP_cons,
               List.countP_nil, Int.ofNat_zero, Int.add_zero]
    cases p a <;> rfl
  | succ m ih =>
    rw [countRange_succ_right, ih, countRange_succ_right]
    have hEq : a + ((m + 1 : Nat) : Int) = a + 1 + (m : Int) := by omega
    rw [hEq]
    omega

theorem countRange_split (p : Int → Bool) (a : Int) (l1 l2 : Nat) :
    countRange p a (l1 + l2) = countRange p a l1 + countRange p (a + (l1 : Int)) l2 := by
  induction l2 with
  | zero => simp [countRange_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, countRange_succ_right, ih, countRange_succ_right]
    have hEq : a + ((l1 + m : Nat) : Int) = a + (l1 : Int) + (m : Int) := by omega
    rw [hEq]
    omega

theorem countRange_le (p : Int → Bool) (a : Int) (len : Nat) :
    countRange p a len ≤ len := by
  induction len with
  | zero => simp [countRange_zero]
  | succ m ih =>
    rw [countRange_succ_right]
    split <;> omega

theorem countRange_congr {p q : Int → Bool} {a : Int} {len : Nat}
    (h : ∀ x : Int, a ≤ x → x < a + (len : Int) → p x = q x) :
    countRange p a len = countRange q a len := by
  induction len with
  | zero => rfl
  | succ m ih =>
    rw [countRange_succ_right, countRange_succ_right]
    rw [ih (fun x h1 h2 => h x h1 (by omega))]
    rw [h (a + (m : Int)) (by omega) (by omega)]

theorem countRange_eq_zero_iff (p : Int → Bool) (a : Int) (len : Nat) :
    countRange p a len = 0 ↔ ∀ x : Int, a ≤ x → x < a + (len : Int) → p x = false := by
  induction len with
  | zero =>
    simp only [countRange_zero, Int.ofNat_zero, Int.add_zero, true_iff]
    intro x h1 h2; omega
  | succ m ih =>
    rw [countRange_succ_right]
    constructor
    · intro h0 x h1 h2
      have hL : countRange p a m = 0 := by split at h0 <;> omega
      have hR : p (a + (m : Int)) = false := by
        cases hpm : p (a + (m : Int)) with
        | false => rfl
        | true => simp [hpm] at h0
      by_cases hlt : x < a + (m : Int)
      · exact (ih.mp hL) x h1 hlt
      · have hx : x = a + (m : Int) := by omega
        rw [hx]; exact hR
    · intro hall
      have hL : countRange p a m = 0 := ih.mpr (fun x h1 h2 => hall x h1 (by omega))
      have hR : p (a + (m : Int)) = false := hall (a + (m : Int)) (by omega) (by omega)
      simp [hL, hR]

theorem countRange_mono {p q : Int → Bool} {a : Int} {len : Nat}
    (h : ∀ x : Int, a ≤ x → x < a + (len : Int) → p x = true → q x = true) :
    countRange p a len ≤ countRange q a len := by
  induction len with
  | zero => simp [countRange_zero]
  | succ m ih =>
    rw [countRange_succ_right, countRange_succ_right]
    have hle := ih (fun x h1 h2 hp => h x h1 (by omega) hp)
    cases hp : p (a + (m : Int)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split <;> omega
    | true =>
      have hq := h (a + (m : Int)) (by omega) (by omega) hp
      simp [hq]; omega

theorem countRange_eq_of_imp_and_eq {p q : Int → Bool} {a : Int} {len : Nat}
    (himp : ∀ x : Int, a ≤ x → x < a + (len : Int) → p x = true → q x = true)
    (heq : countRange p a len = countRange q a len) :
    ∀ x : Int, a ≤ x → x < a + (len : Int) → q x = true → p x = true := by
  induction len with
  | zero => intro x h1 h2; omega
  | succ m ih =>
    rw [countRange_succ_right, countRange_succ_right] at heq
    have hle : countRange p a m ≤ countRange q a m :=
      countRange_mono (fun x h1 h2 hp => himp x h1 (by omega) hp)
    have hpt : (if p (a + (m : Int)) then 1 else 0) ≤ (if q (a + (m : Int)) then 1 else 0) := by
      cases hp : p (a + (m : Int)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases q (a + (m : Int)) <;> decide
      | true =>
        have hq := himp (a + (m : Int)) (by omega) (by omega) hp
        simp [hq]
    have hm_eq : countRange p a m = countRange q a m := by omega
    have hpt_eq : (if p (a + (m : Int)) then 1 else 0) = (if q (a + (m : Int)) then 1 else 0) := by omega
    intro x h1 h2 hqx
    by_cases hlt : x < a + (m : Int)
    · exact ih (fun y hy1 hy2 hpy => himp y hy1 (by omega) hpy) hm_eq x h1 hlt hqx
    · have hx : x = a + (m : Int) := by omega
      subst hx
      cases hp : p (a + (m : Int)) with
      | true => rfl
      | false => simp [hp, hqx] at hpt_eq

/-- Exact accounting when updating a single in-range point `u ∈ [a, a + len)` of a predicate. -/
theorem countRange_update (r : Int → Bool) (a u : Int) (v : Bool) (len : Nat)
    (hu1 : a ≤ u) (hu2 : u < a + (len : Int)) :
    countRange (fun x => if x = u then v else r x) a len + (if r u then 1 else 0) =
    countRange r a len + (if v then 1 else 0) := by
  induction len with
  | zero => omega
  | succ m ih =>
    rw [countRange_succ_right, countRange_succ_right]
    by_cases hlt : u < a + (m : Int)
    · have hne : a + (m : Int) ≠ u := by omega
      simp only [hne, ↓reduceIte]
      have hstep := ih hlt
      omega
    · have heq : u = a + (m : Int) := by omega
      subst heq
      have hcongr : countRange (fun x => if x = a + (m : Int) then v else r x) a m =
                    countRange r a m :=
        countRange_congr (fun x _ hx2 => by
          have hne : x ≠ a + (m : Int) := by omega
          simp [hne])
      rw [hcongr]
      simp only [↓reduceIte]
      omega

/-- If `q` agrees with `p` on `[a, a+len)` except swapping two in-range indices `i, j`,
    then `countRange q a len = countRange p a len`. -/
theorem countRange_swap_inside {p q : Int → Bool} {a i j : Int} {len : Nat}
    (hi1 : a ≤ i) (hi2 : i < a + (len : Int))
    (hj1 : a ≤ j) (hj2 : j < a + (len : Int))
    (hij : i ≠ j)
    (hqi : q i = p j) (hqj : q j = p i)
    (hother : ∀ x : Int, a ≤ x → x < a + (len : Int) → x ≠ i → x ≠ j → q x = p x) :
    countRange q a len = countRange p a len := by
  let p1 : Int → Bool := fun x => if x = i then p j else p x
  let p2 : Int → Bool := fun x => if x = j then p i else p1 x
  have h1 : countRange p1 a len + (if p i then 1 else 0) =
            countRange p a len + (if p j then 1 else 0) :=
    countRange_update p a i (p j) len hi1 hi2
  have h2 : countRange p2 a len + (if p1 j then 1 else 0) =
            countRange p1 a len + (if p i then 1 else 0) :=
    countRange_update p1 a j (p i) len hj1 hj2
  have hp1j : p1 j = p j := by
    show (if j = i then p j else p j) = p j
    split <;> rfl
  rw [hp1j] at h2
  have hqeq : countRange q a len = countRange p2 a len := by
    apply countRange_congr
    intro x hx1 hx2
    by_cases hxj : x = j
    · subst hxj; simp [p2, hqj]
    · by_cases hxi : x = i
      · subst hxi; simp [p2, p1, hxj, hqi]
      · simp [p2, p1, hxj, hxi, hother x hx1 hx2 hxi hxj]
  rw [hqeq]
  omega

/-- If `q` agrees with `p` on `[a, a+len)` except at one point `u` where `q u` may differ,
    exact accounting identity. -/
theorem countRange_single_change {p q : Int → Bool} {a u : Int} {len : Nat}
    (hu1 : a ≤ u) (hu2 : u < a + (len : Int))
    (hother : ∀ x : Int, a ≤ x → x < a + (len : Int) → x ≠ u → q x = p x) :
    countRange q a len + (if p u then 1 else 0) =
    countRange p a len + (if q u then 1 else 0) := by
  induction len with
  | zero => omega
  | succ m ih =>
    rw [countRange_succ_right, countRange_succ_right]
    by_cases hlt : u < a + (m : Int)
    · have hne : a + (m : Int) ≠ u := by omega
      have hqm : q (a + (m : Int)) = p (a + (m : Int)) :=
        hother (a + (m : Int)) (by omega) (by omega) hne
      rw [hqm]
      have hstep := ih hlt (fun x hx1 hx2 hne' => hother x hx1 (by omega) hne')
      omega
    · have heq : u = a + (m : Int) := by omega
      subst heq
      have hcongr : countRange q a m = countRange p a m :=
        countRange_congr (fun x hx1 hx2 => hother x hx1 (by omega) (by omega))
      rw [hcongr]
      omega

/-- Bounded affine permutation of type `(k, n)`. -/
structure BAP (k n : Nat) where
  hn : 2 ≤ n
  f : Int → Int
  inv : Int → Int
  left_inv : ∀ x, inv (f x) = x
  right_inv : ∀ y, f (inv y) = y
  periodic : ∀ x, f (x + (n : Int)) = f x + (n : Int)
  bounded_lo : ∀ x, x ≤ f x
  bounded_hi : ∀ x, f x ≤ x + (n : Int)
  wrap_total : countRange (fun x => decide ((n : Int) ≤ f x)) 0 n = k

namespace BAP

theorem periodic_mul {k n : Nat} (F : BAP k n) (x : Int) (q : Int) :
    F.f (x + q * (n : Int)) = F.f x + q * (n : Int) := by
  have hnat : ∀ (y : Int) (d : Nat), F.f (y + (d : Int) * (n : Int)) = F.f y + (d : Int) * (n : Int) := by
    intro y d
    induction d with
    | zero => simp
    | succ d ih =>
      have hd : ((d + 1 : Nat) : Int) * (n : Int) = (d : Int) * (n : Int) + (n : Int) := by
        have hc : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by omega
        rw [hc, Int.add_mul, Int.one_mul]
      have h1 : y + ((d + 1 : Nat) : Int) * (n : Int) = (y + (d : Int) * (n : Int)) + (n : Int) := by omega
      rw [h1, F.periodic, ih]
      omega
  cases q with
  | ofNat m => exact hnat x m
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
    rw [hneg]
    have hshift := hnat (x + -((m + 1 : Nat) : Int) * (n : Int)) (m + 1)
    have hcancel : (x + -((m + 1 : Nat) : Int) * (n : Int)) + ((m + 1 : Nat) : Int) * (n : Int) = x := by
      rw [Int.neg_mul]; omega
    rw [hcancel] at hshift
    rw [Int.neg_mul] at hshift ⊢
    omega

theorem injective {k n : Nat} (F : BAP k n) {x y : Int} (h : F.f x = F.f y) : x = y := by
  have := congrArg F.inv h
  simpa [F.left_inv] using this

/-- Cyclic interval column rank `rk_f([a, b]) = #{x ∈ [a, b] : f(x) ≥ b + 1}`. -/
def rk {k n : Nat} (F : BAP k n) (a : Int) (len : Nat) : Nat :=
  countRange (fun x => decide (a + (len : Int) ≤ F.f x)) a len

/-- Loop-free condition: `∀ x, x < f x`. -/
def LoopFree {k n : Nat} (F : BAP k n) : Prop :=
  ∀ x : Int, x < F.f x

/-- Minimal cyclic adjacent interval `[0, r]` (`1 ≤ r < n - 1`):
    * `rk([r+1, n-1]) = k - 1`  (i.e. `dim(C ∩ ℂ^[0,r]) = 1`),
    * `rk([r, n-1]) = k`        (i.e. `dim(C ∩ ℂ^[0,r-1]) = 0`),
    * `rk([r+1, n]) = k`        (i.e. `dim(C ∩ ℂ^[1,r]) = 0`). -/
structure MinimalInterval {k n : Nat} (F : BAP k n) (r : Nat) : Prop where
  hr_lo : 1 ≤ r
  hr_hi : r + 1 < n
  hk_pos : 1 ≤ k
  rk_full : F.rk ((r + 1 : Nat) : Int) (n - (r + 1)) = k - 1
  rk_left : F.rk (r : Int) (n - r) = k
  rk_right : F.rk ((r + 1 : Nat) : Int) (n - r) = k

/-! ### Lemma 2.3 (a): The 5-Line `f(r) = n` Theorem -/

theorem lemma_2_3_a_f_r_eq_n {k n : Nat} (F : BAP k n) (hlf : F.LoopFree)
    {r : Nat} (hm : F.MinimalInterval r) :
    F.f (r : Int) = (n : Int) ∧
    (∀ i : Int, 0 ≤ i → i < (r : Int) → F.f i ≤ (n : Int) - 1) ∧
    (∀ x : Int, (r + 1 : Int) ≤ x → x < (n : Int) → F.f x ≠ (n : Int)) := by
  have hr_le : r + 1 ≤ n := by have := hm.hr_hi; omega
  have hnr_eq : (r : Int) + ((n - r : Nat) : Int) = (n : Int) := by omega
  have hnr1_eq : ((r + 1 : Nat) : Int) + ((n - (r + 1) : Nat) : Int) = (n : Int) := by omega
  have hnr2_eq : ((r + 1 : Nat) : Int) + ((n - r : Nat) : Int) = (n : Int) + 1 := by omega
  -- 1. Rewrite rk_left, rk_full, rk_right explicitly
  have hLeft : countRange (fun x => decide ((n : Int) ≤ F.f x)) (r : Int) (n - r) = k := by
    have := hm.rk_left; unfold rk at this; rw [hnr_eq] at this; exact this
  have hFull : countRange (fun x => decide ((n : Int) ≤ F.f x)) ((r + 1 : Nat) : Int) (n - (r + 1)) = k - 1 := by
    have := hm.rk_full; unfold rk at this; rw [hnr1_eq] at this; exact this
  have hRight : countRange (fun x => decide ((n : Int) + 1 ≤ F.f x)) ((r + 1 : Nat) : Int) (n - r) = k := by
    have := hm.rk_right; unfold rk at this; rw [hnr2_eq] at this; exact this
  -- 2. Split [0, n-1] = [0, r-1] ∪ [r, n-1]
  have hSplit0 : countRange (fun x => decide ((n : Int) ≤ F.f x)) 0 r +
                 countRange (fun x => decide ((n : Int) ≤ F.f x)) (r : Int) (n - r) = k := by
    have hs := countRange_split (fun x => decide ((n : Int) ≤ F.f x)) 0 r (n - r)
    have hadd : r + (n - r) = n := by omega
    rw [hadd, F.wrap_total] at hs
    simpa [Int.zero_add] using hs.symm
  have hPrefix0 : countRange (fun x => decide ((n : Int) ≤ F.f x)) 0 r = 0 := by omega
  have hPrefix : ∀ i : Int, 0 ≤ i → i < (r : Int) → F.f i ≤ (n : Int) - 1 := by
    intro i hi1 hi2
    have hfalse := (countRange_eq_zero_iff _ 0 r).mp hPrefix0 i (by omega) (by omega)
    simp only [decide_eq_false_iff_not, Int.not_le] at hfalse
    omega
  -- 3. Split [r, n-1] = {r} ∪ [r+1, n-1] to get f(r) ≥ n
  have hSplitR : countRange (fun x => decide ((n : Int) ≤ F.f x)) (r : Int) (n - r) =
      (if decide ((n : Int) ≤ F.f (r : Int)) then 1 else 0) +
      countRange (fun x => decide ((n : Int) ≤ F.f x)) ((r + 1 : Nat) : Int) (n - (r + 1)) := by
    have heqLen : n - r = (n - (r + 1)) + 1 := by omega
    rw [heqLen, countRange_succ_left]
    have hcast : (r : Int) + 1 = ((r + 1 : Nat) : Int) := by omega
    rw [hcast]
  have hfr_ge : (n : Int) ≤ F.f (r : Int) := by
    have hk := hm.hk_pos
    rw [hLeft, hFull] at hSplitR
    by_cases h : (n : Int) ≤ F.f (r : Int)
    · exact h
    · simp [h] at hSplitR; omega
  -- 4. Split [r+1, n] = [r+1, n-1] ∪ {n} using f(n) = f(0) + n ≥ n + 1
  have hfn_gt : (n : Int) + 1 ≤ F.f (n : Int) := by
    have h0 := hlf 0
    have hp := F.periodic 0
    rw [Int.zero_add] at hp
    omega
  have hSplitN : countRange (fun x => decide ((n : Int) + 1 ≤ F.f x)) ((r + 1 : Nat) : Int) (n - r) =
      countRange (fun x => decide ((n : Int) + 1 ≤ F.f x)) ((r + 1 : Nat) : Int) (n - (r + 1)) + 1 := by
    have heqLen : n - r = (n - (r + 1)) + 1 := by omega
    rw [heqLen, countRange_succ_right, hnr1_eq]
    simp [hfn_gt]
  have hTailGt : countRange (fun x => decide ((n : Int) + 1 ≤ F.f x)) ((r + 1 : Nat) : Int) (n - (r + 1)) = k - 1 := by
    omega
  have hTailNe : ∀ x : Int, (r + 1 : Int) ≤ x → x < (n : Int) → F.f x ≠ (n : Int) := by
    intro x hx1 hx2 hfxn
    have hge : decide ((n : Int) ≤ F.f x) = true := by simp [hfxn]
    have hgt : decide ((n : Int) + 1 ≤ F.f x) = true :=
      countRange_eq_of_imp_and_eq
        (p := fun y => decide ((n : Int) + 1 ≤ F.f y))
        (q := fun y => decide ((n : Int) ≤ F.f y))
        (a := ((r + 1 : Nat) : Int))
        (len := n - (r + 1))
        (fun y _ _ hy => by simp only [decide_eq_true_eq] at hy ⊢; omega)
        (by rw [hTailGt, hFull])
        x (by omega) (by omega) hge
    simp only [decide_eq_true_eq] at hgt
    omega
  -- 5. Since f is surjective, pick u = inv(n). By boundedness 0 ≤ u ≤ n; exclude all u ≠ r.
  let u := F.inv (n : Int)
  have hfu : F.f u = (n : Int) := F.right_inv (n : Int)
  have hu_lo : 0 ≤ u := by have := F.bounded_hi u; omega
  have hu_hi : u ≤ (n : Int) := by have := F.bounded_lo u; omega
  have hu_ne_n : u ≠ (n : Int) := by intro h; rw [h] at hfu; omega
  have hu_ge_r : (r : Int) ≤ u := by
    apply Classical.byContradiction; intro hlt
    have := hPrefix u hu_lo (by omega)
    omega
  have hu_eq_r : u = (r : Int) := by
    apply Classical.byContradiction; intro hne
    have := hTailNe u (by omega) (by omega)
    exact this hfu
  rw [hu_eq_r] at hfu
  exact ⟨hfu, hPrefix, hTailNe⟩

/-! ### Lemma 2.3 (b): `+1`-Bridge Equivalence `f(r+1) < n ↔ rk([r+2, n-1]) = k - 1` -/

theorem lemma_2_3_b_bridge_equiv {k n : Nat} (F : BAP k n)
    {r : Nat} (hm : F.MinimalInterval r) (hr2 : r + 2 ≤ n) :
    F.f ((r + 1 : Nat) : Int) < (n : Int) ↔
    F.rk ((r + 2 : Nat) : Int) (n - (r + 2)) = k - 1 := by
  have hnr1_eq : ((r + 1 : Nat) : Int) + ((n - (r + 1) : Nat) : Int) = (n : Int) := by omega
  have hnr2_eq : ((r + 2 : Nat) : Int) + ((n - (r + 2) : Nat) : Int) = (n : Int) := by omega
  have hFull : countRange (fun x => decide ((n : Int) ≤ F.f x)) ((r + 1 : Nat) : Int) (n - (r + 1)) = k - 1 := by
    have := hm.rk_full; unfold rk at this; rw [hnr1_eq] at this; exact this
  have hSplit : countRange (fun x => decide ((n : Int) ≤ F.f x)) ((r + 1 : Nat) : Int) (n - (r + 1)) =
      (if decide ((n : Int) ≤ F.f ((r + 1 : Nat) : Int)) then 1 else 0) +
      countRange (fun x => decide ((n : Int) ≤ F.f x)) ((r + 2 : Nat) : Int) (n - (r + 2)) := by
    have hlen : n - (r + 1) = (n - (r + 2)) + 1 := by omega
    rw [hlen, countRange_succ_left]
    have hc : ((r + 1 : Nat) : Int) + 1 = ((r + 2 : Nat) : Int) := by omega
    rw [hc]
  unfold rk
  rw [hnr2_eq]
  rw [hFull] at hSplit
  constructor
  · intro hlt
    have hfalse : decide ((n : Int) ≤ F.f ((r + 1 : Nat) : Int)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfalse] at hSplit
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hSplit
    exact hSplit.symm
  · intro heq
    rw [heq] at hSplit
    apply Classical.byContradiction; intro hge
    have htrue : decide ((n : Int) ≤ F.f ((r + 1 : Nat) : Int)) = true := by
      simp only [decide_eq_true_eq]; omega
    rw [htrue] at hSplit
    simp only [↓reduceIte] at hSplit
    omega

/-! ### Bounded Affine Bruhat Codimension-1 Covers -/

/-- `Codim1Cover F G i j` states that `G` is obtained from `F` by a single unblocked
    bounded affine transposition `(i, j)` (`i < j < i + n`, `F.f i < F.f j`), i.e. `G <_1 F`
    in bounded affine Bruhat order. -/
structure Codim1Cover {k n : Nat} (F G : BAP k n) (i j : Int) : Prop where
  hij_lo : i < j
  hij_hi : j < i + (n : Int)
  hf_lt : F.f i < F.f j
  no_blocker : ∀ t : Int, i < t → t < j → ¬(F.f i < F.f t ∧ F.f t < F.f j)
  swap_i : ∀ q : Int, G.f (i + q * (n : Int)) = F.f j + q * (n : Int)
  swap_j : ∀ q : Int, G.f (j + q * (n : Int)) = F.f i + q * (n : Int)
  swap_other : ∀ x : Int,
    (∀ q : Int, x ≠ i + q * (n : Int)) →
    (∀ q : Int, x ≠ j + q * (n : Int)) →
    G.f x = F.f x

/-- Shifting the representative `(i, j)` by any integer multiple `q * n` yields an
    equivalent `Codim1Cover` witness for the exact same `G <_1 F`. -/
theorem Codim1Cover.shift {k n : Nat} {F G : BAP k n} {i j : Int}
    (hc : Codim1Cover F G i j) (s : Int) :
    Codim1Cover F G (i + s * (n : Int)) (j + s * (n : Int)) where
  hij_lo := by have := hc.hij_lo; omega
  hij_hi := by have := hc.hij_hi; omega
  hf_lt := by
    rw [F.periodic_mul, F.periodic_mul]
    have := hc.hf_lt; omega
  no_blocker := by
    intro t ht1 ht2 ⟨h1, h2⟩
    have h1' : F.f i < F.f (t - s * (n : Int)) := by
      have hp := F.periodic_mul (t - s * (n : Int)) s
      have heq : t - s * (n : Int) + s * (n : Int) = t := by omega
      rw [heq] at hp
      rw [F.periodic_mul] at h1
      omega
    have h2' : F.f (t - s * (n : Int)) < F.f j := by
      have hp := F.periodic_mul (t - s * (n : Int)) s
      have heq : t - s * (n : Int) + s * (n : Int) = t := by omega
      rw [heq] at hp
      rw [F.periodic_mul] at h2
      omega
    exact hc.no_blocker (t - s * (n : Int)) (by omega) (by omega) ⟨h1', h2'⟩
  swap_i := by
    intro q
    have h1 : i + s * (n : Int) + q * (n : Int) = i + (s + q) * (n : Int) := by
      rw [Int.add_mul]; omega
    rw [h1, hc.swap_i (s + q), F.periodic_mul, Int.add_mul]
    omega
  swap_j := by
    intro q
    have h1 : j + s * (n : Int) + q * (n : Int) = j + (s + q) * (n : Int) := by
      rw [Int.add_mul]; omega
    rw [h1, hc.swap_j (s + q), F.periodic_mul, Int.add_mul]
    omega
  swap_other := by
    intro x hxi hxj
    apply hc.swap_other
    · intro q hEq
      apply hxi (q - s)
      rw [Int.sub_mul]; omega
    · intro q hEq
      apply hxj (q - s)
      rw [Int.sub_mul]; omega

/-- For any `x`, at most one of `x ≡ i (mod n)` or `x ≡ j (mod n)` holds, and if `x = i + q*n`
    then `G.f x > F.f x`, while if `x = j + q*n` then `G.f x < F.f x`. -/
theorem Codim1Cover.strict_inc_at_i {k n : Nat} {F G : BAP k n} {i j : Int}
    (hc : Codim1Cover F G i j) (q : Int) :
    F.f (i + q * (n : Int)) < G.f (i + q * (n : Int)) := by
  rw [hc.swap_i, F.periodic_mul]
  have := hc.hf_lt; omega

theorem Codim1Cover.strict_dec_at_j {k n : Nat} {F G : BAP k n} {i j : Int}
    (hc : Codim1Cover F G i j) (q : Int) :
    G.f (j + q * (n : Int)) < F.f (j + q * (n : Int)) := by
  rw [hc.swap_j, F.periodic_mul]
  have := hc.hf_lt; omega

/-- Helper: within any interval of length `≤ n`, an arithmetic progression `u + q*n` hits at most one point. -/
theorem unique_mod_in_interval {n : Nat} (hn : 1 ≤ n) {a u x1 x2 q1 q2 : Int}
    (hx1a : a ≤ x1) (hx1b : x1 < a + (n : Int))
    (hx2a : a ≤ x2) (hx2b : x2 < a + (n : Int))
    (h1 : x1 = u + q1 * (n : Int)) (h2 : x2 = u + q2 * (n : Int)) :
    x1 = x2 := by
  have hdiff : (q1 - q2) * (n : Int) = x1 - x2 := by rw [Int.sub_mul]; omega
  have hbd1 : -(n : Int) < (q1 - q2) * (n : Int) := by omega
  have hbd2 : (q1 - q2) * (n : Int) < (n : Int) := by omega
  have hq : q1 - q2 = 0 := by
    by_cases hp : 1 ≤ q1 - q2
    · have : (n : Int) ≤ (q1 - q2) * (n : Int) := by
        have hpos : (0 : Int) ≤ (n : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_right hp hpos
        simpa using this
      omega
    · by_cases hneg : q1 - q2 ≤ -1
      · have : (q1 - q2) * (n : Int) ≤ -(n : Int) := by
          have hpos : (0 : Int) ≤ (n : Int) := by omega
          have := Int.mul_le_mul_of_nonneg_right hneg hpos
          simpa using this
        omega
      · omega
  have hqeq : q1 = q2 := by omega
  rw [h1, h2, hqeq]

/-- General interval rank-drop lemma: if `G <_1 F` via `(i, j)` and `rk_G([a, a+len-1]) < rk_F([a, a+len-1])`
    with `len ≤ n`, then there exists a shift `(i', j')` of `(i, j)` such that:
    * `j' ∈ [a, a + len - 1]`,
    * `F.f j' ≥ a + len`,
    * `G.f j' = F.f i' < a + len`, and
    * `i' ∉ [a, a + len - 1]` (specifically `i' < a`, since `i' < j' < a + len`). -/
theorem Codim1Cover.rank_drop_witness {k n : Nat} {F G : BAP k n} {i j : Int}
    (hc : Codim1Cover F G i j) {a : Int} {len : Nat} (hlen : len ≤ n)
    (hdrop : G.rk a len < F.rk a len) :
    ∃ i' j' : Int, Codim1Cover F G i' j' ∧
      a ≤ j' ∧ j' < a + (len : Int) ∧
      i' < a ∧
      a + (len : Int) ≤ F.f j' ∧
      F.f i' < a + (len : Int) := by
  unfold rk at hdrop
  -- There must exist some x ∈ [a, a+len-1] with F.f x ≥ a+len and G.f x < a+len
  have hex : ∃ x : Int, a ≤ x ∧ x < a + (len : Int) ∧
      a + (len : Int) ≤ F.f x ∧ G.f x < a + (len : Int) := by
    apply Classical.byContradiction; intro hno
    have hle : countRange (fun x => decide (a + (len : Int) ≤ F.f x)) a len ≤
               countRange (fun x => decide (a + (len : Int) ≤ G.f x)) a len := by
      apply countRange_mono
      intro x hx1 hx2 hfx
      simp only [decide_eq_true_eq] at hfx ⊢
      apply Classical.byContradiction; intro hgx
      exact hno ⟨x, hx1, hx2, hfx, by omega⟩
    omega
  rcases hex with ⟨x, hx1, hx2, hfx_ge, hgx_lt⟩
  -- Since G.f x < F.f x, x must be congruent to j mod n (cannot be i mod n or other)
  have hxj : ∃ q : Int, x = j + q * (n : Int) := by
    apply Classical.byContradiction; intro hnotj
    have hnoti : ∀ q : Int, x ≠ i + q * (n : Int) := by
      intro q hEq
      have hinc := hc.strict_inc_at_i q
      rw [← hEq] at hinc
      omega
    have heq := hc.swap_other x hnoti (fun q hEq => hnotj ⟨q, hEq⟩)
    omega
  rcases hxj with ⟨q, hxq⟩
  let i' := i + q * (n : Int)
  let j' := j + q * (n : Int)
  have hc' : Codim1Cover F G i' j' := hc.shift q
  have hj'eq : j' = x := hxq.symm
  have hfi'_lt : F.f i' < a + (len : Int) := by
    have hgj' : G.f j' = F.f i' := by
      have := hc'.swap_j 0; simpa using this
    rw [← hgj', hj'eq]; exact hgx_lt
  -- Could i' lie inside [a, a+len-1]? If so, swapping i' and j' inside [a, a+len-1] preserves rk!
  have hi'_lt_a : i' < a := by
    apply Classical.byContradiction; intro hge
    have hi'1 : a ≤ i' := by omega
    have hi'2 : i' < a + (len : Int) := by have := hc'.hij_lo; omega
    have hj'1 : a ≤ j' := by omega
    have hj'2 : j' < a + (len : Int) := by omega
    have hne : i' ≠ j' := by have := hc'.hij_lo; omega
    have hgi' : G.f i' = F.f j' := by have := hc'.swap_i 0; simpa using this
    have hgj' : G.f j' = F.f i' := by have := hc'.swap_j 0; simpa using this
    have heqRk : countRange (fun y => decide (a + (len : Int) ≤ G.f y)) a len =
                 countRange (fun y => decide (a + (len : Int) ≤ F.f y)) a len := by
      apply countRange_swap_inside hi'1 hi'2 hj'1 hj'2 hne
      · simp [hgi']
      · simp [hgj']
      · intro y hy1 hy2 hyni hynj
        have hnoi : ∀ s : Int, y ≠ i' + s * (n : Int) := by
          intro s hEq
          have := unique_mod_in_interval (by have := F.hn; omega)
            hy1 (by omega) hi'1 (by omega) hEq (by simp : i' = i' + 0 * (n : Int))
          exact hyni this
        have hnoj : ∀ s : Int, y ≠ j' + s * (n : Int) := by
          intro s hEq
          have := unique_mod_in_interval (by have := F.hn; omega)
            hy1 (by omega) hj'1 (by omega) hEq (by simp : j' = j' + 0 * (n : Int))
          exact hynj this
        rw [hc'.swap_other y hnoi hnoj]
    omega
  exact ⟨i', j', hc', by omega, by omega, hi'_lt_a, by rw [hj'eq]; exact hfx_ge, hfi'_lt⟩

/-! ### Lemma 2.3 (c): 3-Line Local Bruhat Blocking -/

theorem lemma_2_3_c_local_bruhat_blocking {k n : Nat} (F G : BAP k n) (hlf : F.LoopFree)
    {r : Nat} (hm : F.MinimalInterval r) {i j : Int} (hc : Codim1Cover F G i j) :
    k - 1 ≤ G.rk ((r + 1 : Nat) : Int) (n - (r + 1)) := by
  apply Classical.byContradiction; intro hlt
  have hdrop : G.rk ((r + 1 : Nat) : Int) (n - (r + 1)) <
               F.rk ((r + 1 : Nat) : Int) (n - (r + 1)) := by
    rw [hm.rk_full]; omega
  rcases hc.rank_drop_witness (by omega) hdrop with ⟨i', j', hc', hj1, hj2, hi_lt, hfj_ge, hfi_lt⟩
  have hr_le : r + 1 ≤ n := by have := hm.hr_hi; omega
  have hnr1 : ((r + 1 : Nat) : Int) + ((n - (r + 1) : Nat) : Int) = (n : Int) := by omega
  rw [hnr1] at hj2 hfj_ge hfi_lt
  obtain ⟨hfr, _, htail_ne⟩ := lemma_2_3_a_f_r_eq_n F hlf hm
  -- f(j') ≠ n, so f(j') ≥ n + 1
  have hfj_gt : (n : Int) < F.f j' := by
    have := htail_ne j' (by omega) hj2
    omega
  -- i' ≤ r, and i' ≠ r because f(r) = n while f(i') < n
  have hi_ne_r : i' ≠ (r : Int) := by
    intro h; rw [h, hfr] at hfi_lt; omega
  have hi_lt_r : i' < (r : Int) := by omega
  -- Therefore t = r strictly blocks (i', j') in Bruhat order!
  exact hc'.no_blocker (r : Int) hi_lt_r (by omega) ⟨by omega, by omega⟩

/-! ### Theorem 6.3 Case 5: Exhaustive Codimension-1 Bruhat Analysis at `r = 3` -/

/-- Case 5, forbidden pair `{0, 3}`: NO codim-1 cover `G <_1 F` can turn both `1` and `2` into loops. -/
theorem thm_6_3_case5_no_pair_03 {k n : Nat} (F G : BAP k n) (hlf : F.LoopFree)
    (hm : F.MinimalInterval 3) {i j : Int} (hc : Codim1Cover F G i j) :
    ¬(G.f 1 = 1 ∧ G.f 2 = 2) := by
  intro ⟨hg1, hg2⟩
  have hf1 : 1 < F.f 1 := hlf 1
  have hf2 : 2 < F.f 2 := hlf 2
  -- Both 1 and 2 must strictly decrease under G, so both must be ≡ j (mod n)
  have h1j : ∃ q1 : Int, (1 : Int) = j + q1 * (n : Int) := by
    apply Classical.byContradiction; intro hno
    have hnoti : ∀ q : Int, (1 : Int) ≠ i + q * (n : Int) := by
      intro q hEq; have := hc.strict_inc_at_i q; rw [← hEq] at this; omega
    have := hc.swap_other 1 hnoti (fun q hEq => hno ⟨q, hEq⟩)
    omega
  have h2j : ∃ q2 : Int, (2 : Int) = j + q2 * (n : Int) := by
    apply Classical.byContradiction; intro hno
    have hnoti : ∀ q : Int, (2 : Int) ≠ i + q * (n : Int) := by
      intro q hEq; have := hc.strict_inc_at_i q; rw [← hEq] at this; omega
    have := hc.swap_other 2 hnoti (fun q hEq => hno ⟨q, hEq⟩)
    omega
  rcases h1j with ⟨q1, hq1⟩
  rcases h2j with ⟨q2, hq2⟩
  have hhn : 5 ≤ n := by have := hm.hr_hi; omega
  have heq := unique_mod_in_interval (by omega)
    (a := 0) (u := j) (x1 := 1) (x2 := 2) (by omega) (by omega) (by omega) (by omega) hq1 hq2
  omega

/-- Case 5, forbidden pair `{1, 2}`: NO codim-1 cover `G <_1 F` can drop `rk([3, n])` below `k`. -/
theorem thm_6_3_case5_no_pair_12 {k n : Nat} (F G : BAP k n) (hlf : F.LoopFree)
    (hm : F.MinimalInterval 3) {i j : Int} (hc : Codim1Cover F G i j) :
    ¬(G.rk 3 (n - 2) < k) := by
  intro hlt
  have hhn : 5 ≤ n := by have := hm.hr_hi; omega
  obtain ⟨hfr, _, htail_ne⟩ := lemma_2_3_a_f_r_eq_n F hlf hm
  have hfr3 : F.f 3 = (n : Int) := hfr
  -- First compute F.rk 3 (n - 2) = k (since [3, n] = {3} ∪ [4, n] and f(3) = n < n + 1 while rk([4, n]) = k)
  have hFrk : F.rk 3 (n - 2) = k := by
    unfold rk
    have hlen : n - 2 = (n - 3) + 1 := by omega
    rw [hlen, countRange_succ_left]
    have hc1 : (3 : Int) + (((n - 3 + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    rw [hc1]
    have hnot3 : decide ((n : Int) + 1 ≤ F.f 3) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hnot3]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hrm := hm.rk_right
    unfold rk at hrm
    have hc2 : ((3 + 1 : Nat) : Int) + ((n - 3 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hc2] at hrm
    simpa using hrm
  have hdrop : G.rk 3 (n - 2) < F.rk 3 (n - 2) := by rw [hFrk]; exact hlt
  rcases hc.rank_drop_witness (by omega) hdrop with ⟨i', j', hc', hj1, hj2, hi_lt, hfj_ge, hfi_lt⟩
  have h3len : (3 : Int) + ((n - 2 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [h3len] at hj2 hfj_ge hfi_lt
  -- Note j' ≠ 3 because F.f 3 = n < n + 1 ≤ F.f j'
  have hj_gt_3 : 3 < j' := by
    have hne : j' ≠ 3 := by intro h; rw [h, hfr3] at hfj_ge; omega
    omega
  -- Check F.f i' < n: can F.f i' = n? Since F.f 3 = n and F is injective, i' ≠ 3 (as i' < 3) gives F.f i' ≠ n!
  have hfi_lt_n : F.f i' < (n : Int) := by
    have hne : F.f i' ≠ (n : Int) := by
      intro h; have := F.injective (h.trans hfr3.symm); omega
    omega
  -- Therefore t = 3 strictly blocks (i', j') in Bruhat order!
  exact hc'.no_blocker 3 hi_lt hj_gt_3 ⟨by omega, by omega⟩

/-- Case 5, forbidden pair `{0, 2}`: NO codim-1 cover `G <_1 F` can simultaneously make `1` a loop
    (`G.f 1 = 1`) and drop `rk([3, n-1])` below `k` (note `rk([3, n-1]) = k` on `F`). -/
theorem thm_6_3_case5_no_pair_02 {k n : Nat} (F G : BAP k n) (hlf : F.LoopFree)
    (hm : F.MinimalInterval 3) {i j : Int} (hc : Codim1Cover F G i j) :
    ¬(G.f 1 = 1 ∧ G.rk 3 (n - 3) < k) := by
  intro ⟨hg1, hdrop_k⟩
  have hhn : 5 ≤ n := by have := hm.hr_hi; omega
  obtain ⟨hfr, hpref, htail_ne⟩ := lemma_2_3_a_f_r_eq_n F hlf hm
  have hrl : F.rk 3 (n - 3) = k := hm.rk_left
  have hdrop : G.rk 3 (n - 3) < F.rk 3 (n - 3) := by
    rw [hrl]; exact hdrop_k
  rcases hc.rank_drop_witness (by omega) hdrop with ⟨i', j', hc', hj1, hj2, hi_lt, hfj_ge, hfi_lt⟩
  have h3len : (3 : Int) + ((n - 3 : Nat) : Int) = (n : Int) := by omega
  rw [h3len] at hj2 hfj_ge hfi_lt
  -- Since G.f 1 = 1 < F.f 1, 1 must be congruent to j' mod n!
  have h1j : ∃ q : Int, (1 : Int) = j' + q * (n : Int) := by
    apply Classical.byContradiction; intro hno
    have hnoti : ∀ q : Int, (1 : Int) ≠ i' + q * (n : Int) := by
      intro q hEq; have := hc'.strict_inc_at_i q; rw [← hEq] at this; have := hlf 1; omega
    have := hc'.swap_other 1 hnoti (fun q hEq => hno ⟨q, hEq⟩)
    have := hlf 1; omega
  rcases h1j with ⟨q, h1q⟩
  -- Both 1 and j' lie in [0, n-1], so 1 = j'! Contradicts 3 ≤ j'!
  have heq := unique_mod_in_interval (by omega)
    (a := 0) (u := j') (x1 := 1) (x2 := j') (by omega) (by omega) (by omega) (by omega)
    h1q (by simp : j' = j' + 0 * (n : Int))
  omega

/-- Case 5, allowed pair `{0, 1}`: if a codim-1 cover `G <_1 F` drops `rk([2, n-1])` below `k`
    without turning `0` into a coloop (`G.f 0 ≠ n`), then `(1, 3)` is the UNIQUE transposition
    (`G.f 1 = n`, `G.f 3 = F.f 1`, and `G.f x = F.f x` on all `x ∈ [0, n-1] \ {1, 3}`),
    and necessarily `F.f 2 < F.f 1`. -/
theorem thm_6_3_case5_unique_cover_01 {k n : Nat} (F G : BAP k n) (hlf : F.LoopFree)
    (hm : F.MinimalInterval 3) {i j : Int} (hc : Codim1Cover F G i j)
    (hdrop_k : G.rk 2 (n - 2) < k) (hno_coloop0 : G.f 0 ≠ (n : Int)) :
    Codim1Cover F G 1 3 ∧ F.f 2 < F.f 1 := by
  have hhn : 5 ≤ n := by have := hm.hr_hi; omega
  obtain ⟨hfr, hpref, htail_ne⟩ := lemma_2_3_a_f_r_eq_n F hlf hm
  have hfr3 : F.f 3 = (n : Int) := hfr
  -- First compute F.rk 2 (n - 2) = k (since [2, n-1] = {2} ∪ [3, n-1] and F.f 2 ≤ n - 1)
  have hFrk : F.rk 2 (n - 2) = k := by
    unfold rk
    have hlen : n - 2 = (n - 3) + 1 := by omega
    rw [hlen, countRange_succ_left]
    have hc1 : (2 : Int) + (((n - 3 + 1 : Nat) : Int)) = (n : Int) := by omega
    rw [hc1]
    have hf2_le : F.f 2 ≤ (n : Int) - 1 := hpref 2 (by omega) (by omega)
    have hnot2 : decide ((n : Int) ≤ F.f 2) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hnot2]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hlm : countRange (fun x => decide ((3 : Int) + ((n - 3 : Nat) : Int) ≤ F.f x)) 3 (n - 3) = k := hm.rk_left
    have hc2 : (3 : Int) + ((n - 3 : Nat) : Int) = (n : Int) := by omega
    rw [hc2] at hlm
    exact hlm
  have hdrop : G.rk 2 (n - 2) < F.rk 2 (n - 2) := by rw [hFrk]; exact hdrop_k
  rcases hc.rank_drop_witness (by omega) hdrop with ⟨i', j', hc', hj1, hj2, hi_lt, hfj_ge, hfi_lt⟩
  have h2len : (2 : Int) + ((n - 2 : Nat) : Int) = (n : Int) := by omega
  rw [h2len] at hj2 hfj_ge hfi_lt
  -- Step 1: j' ≠ 2 (since F.f 2 ≤ n - 1 < n ≤ F.f j')
  have hj_ne_2 : j' ≠ 2 := by
    intro h; rw [h] at hfj_ge; have := hpref 2 (by omega) (by omega); omega
  -- Step 2: j' cannot be ≥ 4, else F.f j' ≥ n + 1 and t = 3 strictly blocks (i', j')!
  have hj_eq_3 : j' = 3 := by
    apply Classical.byContradiction; intro hne3
    have hj_ge_4 : 4 ≤ j' := by omega
    have hfj_gt : (n : Int) < F.f j' := by
      have := htail_ne j' (by omega) hj2; omega
    exact hc'.no_blocker 3 (by omega) (by omega) ⟨by omega, by omega⟩
  subst hj_eq_3
  have hi_nonneg : 0 ≤ i' := by
    have hgi' : G.f i' = F.f 3 := by have := hc'.swap_i 0; simpa using this
    have hbd := G.bounded_hi i'
    omega
  -- Step 4: Now i' ∈ {0, 1}. Exclude i' = 0 using hno_coloop0 (since i' = 0 sets G.f 0 = F.f 3 = n)!
  have hi_ne_0 : i' ≠ 0 := by
    intro h0; subst h0
    have hg0 : G.f 0 = F.f 3 := by have := hc'.swap_i 0; simpa using this
    omega
  have hi_eq_1 : i' = 1 := by omega
  subst hi_eq_1
  -- Step 5: Now hc' : Codim1Cover F G 1 3! Apply no_blocker at t = 2:
  -- since F.f 2 ≤ n - 1 < n = F.f 3, no_blocker forces ¬(F.f 1 < F.f 2), and F is injective so F.f 2 < F.f 1!
  have hf2_lt_f1 : F.f 2 < F.f 1 := by
    have hf2_lt_f3 : F.f 2 < F.f 3 := by
      have := hpref 2 (by omega) (by omega); omega
    have hnot : ¬(F.f 1 < F.f 2) := fun hlt =>
      hc'.no_blocker 2 (by omega) (by omega) ⟨hlt, hf2_lt_f3⟩
    have hne : F.f 2 ≠ F.f 1 := fun h => by
      have := F.injective h; omega
    omega
  exact ⟨hc', hf2_lt_f1⟩

end BAP
end AmplituhedronABL
