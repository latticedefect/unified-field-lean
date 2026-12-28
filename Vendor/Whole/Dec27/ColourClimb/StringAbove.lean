import Vendor.Whole.Dec27.ColourClimb.OrbitAbove

/-!
# The string of `SU(3)` weighs at most one quark link for each unit of length

Tom, 2026-12-27: "Bound it from above. Prove the string's tension is at most one quark link; thickness stays fixed".

* `lineB`: the straight line round the first side of the slice `a × b × c`. `line_cost`: the plaquettes that touch it carry an action of at most `8a`.
* **`string_above`**, every `N ≥ 3`, `0 < β ≤ 1/2`, every slice `a × b × c`: there is a charged state with an eigenvalue of at least `e^{-(E + 10β) a}` times the norm of the step, `E = quarkCost N β`. The string weighs at most `E + 10β` for each unit of its length, whatever the thickness.
* `share_below`: so its share of a pure box is at least `(15/16) e^{-(E + 10β) t a}`.
* **`string_tension`**, with `twist_grows`: for every `ε > 0`, at strong coupling, on the slices `A × 2L₀ × 2L₀`, the lightest charged state weighs between `(1 - ε) E A - log (16/15)` and `(1 + ε) E A`, for every doubling of `A`, with one `β₀` and one `L₀` for every `N ≥ 3`. **`string_su3`** is `N = 3`.
* **`twist_pinned`**: the angle of the twist as a hole lies between `½ ((1 - ε) E T A - log 2)` and `½ ((1 + ε) E T A + log (16/15))`.

**Triviality check.** `string_above` is a variational bound with one trial state; what makes it work in every volume is that the vacuum of the cut lattice is used and never known. The bound of the tension from above does not need strong coupling beyond `β ≤ 1/2`, but there `E + 10β` is close to `E` only for small `β`.

**What is not here.** The lower bound on slices whose thickness grows is in `StringThick.lean`, with a `β₀` for each `N`. Weak coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

-- An import makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open Real MeasureTheory StatementsV3 Filter Function RH.OneBox RH.CentreFlux RH.ColourOrbits RH.DefectClimb
open RH.TransferOperator hiding hol
open RH.HurwitzGauge (PlaqWeight wilson exists_hasRatio_symm)
open RH.PrimeOrbits (sgn hol hol_update hol_congr continuous_hol hol_append)
open RH.ColourGlue (centre centre_comm centre_pow)

/-! ### The straight line -/

section line

variable {N : ℕ} [NeZero N] {a b c : ℕ}

/-- The site `n` steps along the first side. -/
def atB (a b c n : ℕ) : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) := (Fin.ofNat (a + 1) n, 0, 0)

/-- `n` links in a row along the first side. -/
def lineB (a b c : ℕ) : ℕ → List (((Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) × Fin 3) × Bool)
  | 0 => []
  | n + 1 => lineB a b c n ++ [((atB a b c n, 0), true)]

theorem atB_shift (n : ℕ) : sliceSh (a + 1) (b + 1) (c + 1) 0 (atB a b c n) = atB a b c (n + 1) := by
  refine Prod.ext ?_ rfl
  show finRotate (a + 1) (Fin.ofNat (a + 1) n) = Fin.ofNat (a + 1) (n + 1)
  rw [finRotate_apply]
  refine Fin.ext ?_
  rw [Fin.val_add]
  simp [Fin.ofNat, Nat.add_mod]

theorem atB_close : atB a b c (a + 1) = atB a b c 0 := by
  refine Prod.ext ?_ rfl
  exact Fin.ext (by simp [atB, Fin.ofNat])

theorem lineB_length (n : ℕ) : (lineB a b c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lineB, ih]

theorem mem_lineB {n : ℕ} {l : (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) × Fin 3} (h : l ∈ (lineB a b c n).map Prod.fst) : ∃ k < n, l = (atB a b c k, 0) := by
  induction n with
  | zero => simp [lineB] at h
  | succ n ih =>
    simp only [lineB, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨k, hk, e⟩ := ih h; exact ⟨k, by omega, e⟩
    · exact ⟨n, by omega, h⟩

theorem atB_ne {k n : ℕ} (hk : k < n) (hn : n < a + 1) : atB a b c n ≠ atB a b c k := fun e => by
  have h2 : n % (a + 1) = k % (a + 1) := congrArg (fun q => q.1.val) e
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at h2
  omega

theorem lineB_nodup : ∀ {n : ℕ}, n ≤ a + 1 → ((lineB a b c n).map Prod.fst).Nodup
  | 0, _ => by simp [lineB]
  | n + 1, h => by
    simp only [lineB, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨lineB_nodup (by omega), by simp, fun x hx y hy e => ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_lineB hx
    rw [List.mem_singleton] at hy
    exact atB_ne hk (by omega) (congrArg Prod.fst (hy.symm.trans e.symm))

theorem hol_turnB (g : Rungs N (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))) (U : Links N (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))) (n : ℕ) :
    hol (fl (turn (sliceSh (a + 1) (b + 1) (c + 1)) g U)) (lineB a b c n) = g (atB a b c 0) * hol (fl U) (lineB a b c n) * (g (atB a b c n))⁻¹ := by
  induction n with
  | zero => simp [lineB, hol]
  | succ n ih =>
    have h : fl (turn (sliceSh (a + 1) (b + 1) (c + 1)) g U) (atB a b c n, 0) = g (atB a b c n) * U (atB a b c n) 0 * (g (atB a b c (n + 1)))⁻¹ := by
      show g _ * U _ 0 * (g (sliceSh (a + 1) (b + 1) (c + 1) 0 (atB a b c n)))⁻¹ = _
      rw [atB_shift]
    simp only [lineB, hol_append, ih, hol, sgn, if_true, mul_one, h]
    show _ = g _ * (_ * U (atB a b c n) 0) * _
    group

theorem ell_turn (g : Rungs N (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))) (U : Links N (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))) :
    ell (lineB a b c (a + 1)) (turn (sliceSh (a + 1) (b + 1) (c + 1)) g U) = ell (lineB a b c (a + 1)) U := by
  show qt N (hol _ _) = qt N (hol _ _)
  rw [hol_turnB, atB_close, qt_conj]

theorem hol_flipB (z : SUN N) (U : Links N (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))) : ∀ n, n + 1 ≤ a + 1 →
    hol (fl (twistLinks (RH.OneBox.flip z (a + 1) (b + 1) (c + 1)) U)) (lineB a b c (n + 1)) = z * hol (fl U) (lineB a b c (n + 1))
  | 0, _ => by
    simp only [lineB, List.nil_append, hol, sgn, if_true, mul_one]
    show RH.OneBox.flip z (a + 1) (b + 1) (c + 1) (atB a b c 0) 0 * U (atB a b c 0) 0 = z * U (atB a b c 0) 0
    have : RH.OneBox.flip z (a + 1) (b + 1) (c + 1) (atB a b c 0) 0 = z := if_pos ⟨rfl, by simp [atB]⟩
    rw [this]
  | n + 1, h => by
    have h0 : RH.OneBox.flip z (a + 1) (b + 1) (c + 1) (atB a b c (n + 1)) 0 = 1 := by
      refine if_neg fun h2 => ?_
      have h3 : (n + 1) % (a + 1) = 0 := h2.2
      rw [Nat.mod_eq_of_lt (by omega)] at h3
      omega
    rw [show lineB a b c (n + 1 + 1) = lineB a b c (n + 1) ++ [((atB a b c (n + 1), 0), true)] from rfl, hol_append, hol_append, hol_flipB z U n (by omega)]
    simp only [hol, sgn, if_true, mul_one, mul_assoc]
    show z * (_ * (RH.OneBox.flip z (a + 1) (b + 1) (c + 1) (atB a b c (n + 1)) 0 * U (atB a b c (n + 1)) 0)) = _
    rw [h0, one_mul]; rfl

/-- The turns of a box slice, by the powers of the centre. -/
theorem box_iterate {β : ℝ} (x y z : ℕ) (j : ℕ) (U : Links N (Fin x × Fin y × Fin z)) : (⇑(boxTwistN N β x y z).κ)^[j] U = twistLinks (RH.OneBox.flip (centre N ^ j) x y z) U := by
  show (twistLinks (centreFlip N x y z))^[j] U = _
  rw [twistLinks_iterate]
  funext q k
  show centreFlip N x y z q k ^ j * U q k = RH.OneBox.flip (centre N ^ j) x y z q k * U q k
  unfold centreFlip RH.OneBox.flip
  split_ifs <;> simp

theorem ell_turns (hN : 2 ≤ N) {β : ℝ} (U : Links N (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))) : ∑ j ∈ Finset.range N, ell (lineB a b c (a + 1)) ((⇑(boxTwistN N β (a + 1) (b + 1) (c + 1)).κ)^[j] U) = 0 := by
  have e : ∀ j, ell (lineB a b c (a + 1)) ((⇑(boxTwistN N β (a + 1) (b + 1) (c + 1)).κ)^[j] U) = qt N (centre N ^ j * hol (fl U) (lineB a b c (a + 1))) := fun j => by
    rw [box_iterate]
    show qt N (hol _ _) = _
    rw [hol_flipB _ U a le_rfl]
  simp only [e]
  exact quark_turns hN _

/-- **The plaquettes that touch the line** carry an action of at most `8` for each of its links. -/
theorem line_cost (U : Links N (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))) :
    sAct (sliceSh (a + 1) (b + 1) (c + 1)) U - sCut (sliceSh (a + 1) (b + 1) (c + 1)) (lk (lineB a b c (a + 1))) U ≤ 8 * ((a + 1 : ℕ) : ℝ) := by
  set sh := sliceSh (a + 1) (b + 1) (c + 1) with hsh
  set F := lk (lineB a b c (a + 1)) with hF
  let onL : Fin (a + 1) × Fin (b + 1) × Fin (c + 1) → ℝ := fun x => if x.2 = (0, 0) then 1 else 0
  have onL0 : ∀ x, 0 ≤ onL x := fun x => by show (0 : ℝ) ≤ if x.2 = (0, 0) then 1 else 0; split_ifs <;> norm_num
  have hmem : ∀ x i, (x, i) ∈ F → i = 0 ∧ onL x = 1 := fun x i h => by
    obtain ⟨k, -, e⟩ := mem_lineB (List.mem_toFinset.1 h)
    rw [Prod.mk.injEq] at e
    exact ⟨e.2, by show (if x.2 = (0, 0) then (1 : ℝ) else 0) = 1; rw [if_pos (by rw [e.1]; rfl)]⟩
  have h2 := plaq_nonneg N
  have term : ∀ x (i j : Fin 3), i < j → (plaq N (sPlaq sh U x i j) - if Touch sh F x i j then 0 else plaq N (sPlaq sh U x i j)) ≤ if i = 0 then 2 * (onL x + onL (sh j x)) else 0 := fun x i j hij => by
    have hj0 : j ≠ 0 := fun h => by rw [h] at hij; exact absurd hij (Fin.not_lt_zero i)
    by_cases ht : Touch sh F x i j
    · rw [if_pos ht, sub_zero]
      have h3 := RH.OneBox.plaq_le_two N (sPlaq sh U x i j)
      rcases ht with h | h | h | h
      · obtain ⟨h4, h5⟩ := hmem _ _ h; rw [if_pos h4, h5]; linarith [onL0 (sh j x)]
      · exact absurd (hmem _ _ h).1 hj0
      · obtain ⟨h4, h5⟩ := hmem _ _ h; rw [if_pos h4, h5]; linarith [onL0 x]
      · exact absurd (hmem _ _ h).1 hj0
    · rw [if_neg ht, sub_self]
      split_ifs
      · linarith [onL0 x, onL0 (sh j x)]
      · exact le_rfl
  have s0 : ∑ x, onL x = ((a + 1 : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [onL]
  have s1 : ∑ x, onL (sh 1 x) = ((a + 1 : ℕ) : ℝ) := by
    rw [← s0]
    exact Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (Fin (a + 1))) (Equiv.prodCongr (finRotate (b + 1)) (Equiv.refl (Fin (c + 1))))) onL
  have s2 : ∑ x, onL (sh 2 x) = ((a + 1 : ℕ) : ℝ) := by
    rw [← s0]
    exact Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (Fin (a + 1))) (Equiv.prodCongr (Equiv.refl (Fin (b + 1))) (finRotate (c + 1)))) onL
  calc sAct sh U - sCut sh F U = ∑ x, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (plaq N (sPlaq sh U x i j) - if Touch sh F x i j then 0 else plaq N (sPlaq sh U x i j)) := by
        unfold sAct sCut
        simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ x, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (if i = 0 then 2 * (onL x + onL (sh j x)) else 0) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => term x i j (Finset.mem_filter.1 hj).2
    _ = ∑ x, (2 * (onL x + onL (sh 1 x)) + 2 * (onL x + onL (sh 2 x))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.sum_filter, Fin.sum_univ_three]
        simp [Fin.lt_def]
    _ = 8 * ((a + 1 : ℕ) : ℝ) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, s0, s1, s2]; ring

end line

/-! ### The string -/

variable {N : ℕ} [NeZero N] {β : ℝ}

/-- **The string from above**: on every slice there is a charged state that falls by at most `e^{-(E + 10β) a}` a step against the vacuum. -/
theorem string_above (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) {a b c : ℕ} (ha : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) :
    ∃ f : L2 (linkHaar N (Fin a × Fin b × Fin c)), f ≠ 0 ∧ (boxTwistN N β a b c).proj f = 0 ∧ ∃ l,
      exp (-((quarkCost N β + 10 * β) * a)) * ‖kerOp (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β)‖ ≤ l ∧ kerOp (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) f = l • f := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb1
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc1
  have hu := quarkLink_pos hN hβ hb
  have hk : (Cut.quarkMode N hβ.le).k = exp (-β) * Zq N β * quarkLink N β := rfl
  have hx := (mean_bounds N hβ.le).1
  have hk0 : 0 < (Cut.quarkMode N hβ.le).k := by rw [hk]; exact mul_pos (mul_pos (exp_pos _) (Zq_pos N β)) hu
  have hc : CentralTwist (sliceSh (a + 1) (b + 1) (c + 1)) (centreFlip N (a + 1) (b + 1) (c + 1)) := ⟨centreFlip_central N _ _ _, centreFlip_shift N _ _ _⟩
  obtain ⟨f, h0, hp, l, hl, hf⟩ := orbit_above hβ.le (NeZero.pos N) (boxTwistN N β (a + 1) (b + 1) (c + 1)) hc (fun U => rfl) (lineB_nodup (a := a) (b := b) (c := c) le_rfl) ell_turn (ell_turns (by omega)) line_cost hk0
  refine ⟨f, h0, hp, l, le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hl, hf⟩
  rw [lineB_length]
  have h1 : exp (-(quarkCost N β + 2 * β)) ≤ (Cut.quarkMode N hβ.le).k := by
    rw [hk, neg_add, exp_add, exp_quarkCost hN hβ hb, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hu.le
  calc exp (-((quarkCost N β + 10 * β) * ((a + 1 : ℕ) : ℝ))) = exp (-(quarkCost N β + 2 * β)) ^ (a + 1) * exp (-(β * (8 * ((a + 1 : ℕ) : ℝ)))) := by
        rw [← exp_nat_mul, ← exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le h1 _) (exp_pos _).le

/-- **The share of the charged states from below**, on a box pure to `1/16`. -/
theorem share_below (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) {t a b c : ℕ} (ht : 2 ≤ t) (ha : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) {v : ℝ} (hv : v ≤ 1 / 16) (hp : 1 - v ≤ boxZ N β (2 * t) a b c / boxZ N β t a b c ^ 2) :
    15 / 16 * exp (-((quarkCost N β + 10 * β) * ((t : ℝ) * a))) ≤ share N β t a b c := by
  have : NeZero t := ⟨by omega⟩
  obtain ⟨f, h0, hpf, l, hl, hf⟩ := string_above hN hβ hb ha hb1 hc1
  set T := kerOp (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β)
  have hZ := boxZ_pos' (N := N) (β := β) t a b c
  have h1 : l ^ t ≤ chargedZ N β t a b c := by
    have h2 := pow_le_charged (boxTwistN N β a b c) (NeZero.pos N) (siteKernel_symm _ β) (siteKernel_nonneg _ hβ.le) h0 hpf hf ht
    rw [← boxZ_eq_trZ] at h2; exact h2
  have h4 : 15 / 16 * boxZ N β t a b c ≤ ‖T‖ ^ t := by
    have h5 := boxZ_double_le_norm (N := N) hβ.le ht a b c
    rw [le_div_iff₀ (by positivity)] at hp
    have h6 : (15 / 16 * boxZ N β t a b c) * boxZ N β t a b c ≤ ‖T‖ ^ t * boxZ N β t a b c := by nlinarith [sq_nonneg (boxZ N β t a b c)]
    exact le_of_mul_le_mul_right h6 hZ
  set y := exp (-((quarkCost N β + 10 * β) * a)) with hy
  have hy0 : 0 < y := exp_pos _
  have e : exp (-((quarkCost N β + 10 * β) * ((t : ℝ) * a))) = y ^ t := by rw [hy, ← exp_nat_mul]; congr 1; ring
  unfold share
  rw [e, le_div_iff₀ hZ]
  calc 15 / 16 * y ^ t * boxZ N β t a b c = y ^ t * (15 / 16 * boxZ N β t a b c) := by ring
    _ ≤ y ^ t * ‖T‖ ^ t := mul_le_mul_of_nonneg_left h4 (pow_nonneg hy0.le t)
    _ = (y * ‖T‖) ^ t := (mul_pow _ _ _).symm
    _ ≤ l ^ t := pow_le_pow_left₀ (mul_nonneg hy0.le (norm_nonneg _)) hl t
    _ ≤ _ := h1

/-- A quark link costs at least 1 once `β ≤ 1/96`. -/
theorem one_le_cost (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 96) : 1 ≤ quarkCost N β := by
  have h := orbitMass_big hN hβ hb
  rw [orbitMass_eq_cost] at h
  by_contra hno
  have h1 := exp_le_exp.2 (show 4 * quarkCost N β ≤ 4 by linarith [not_le.1 hno])
  have h2 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
  have h3 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4
  norm_num at h3
  linarith

/-- **The tension of the string is one quark link**, from both sides: at strong coupling, every plaquette in, on the slices `A × 2L₀ × 2L₀`, `A = 2^(k+1) L₀`, for every `k` and every `N ≥ 3` at once. There is a charged state that weighs at most `(1 + ε) E A`, and none weighs less than `(1 - ε) E A - log (16/15)`. -/
theorem string_tension {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → ∀ k : ℕ,
    (∃ f : L2 (linkHaar N (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))), f ≠ 0 ∧ (boxTwistN N β (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)).proj f = 0 ∧ ∃ l,
      exp (-((1 + ε) * quarkCost N β * ((2 * (2 ^ k * L₀) : ℕ) : ℝ))) * ‖kerOp (linkHaar N (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))) (siteKernel N (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β)‖ ≤ l ∧
        kerOp _ (siteKernel N (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β) f = l • f) ∧
    ∀ f : L2 (linkHaar N (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))), f ≠ 0 → (boxTwistN N β (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)).proj f = 0 → ∀ l : ℝ, 0 ≤ l →
      kerOp _ (siteKernel N (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β) f = l • f →
        l ≤ 16 / 15 * exp (-((1 - ε) * quarkCost N β * ((2 * (2 ^ k * L₀) : ℕ) : ℝ))) * ‖kerOp (linkHaar N (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))) (siteKernel N (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β)‖ := by
  obtain ⟨β₁, h1, L₀, h3, h⟩ := twist_grows hε hε1
  refine ⟨min β₁ (min (ε / 10) (1 / 96)), by positivity, L₀, h3, fun N _ hN β hβ hb k => ⟨?_, h N hN β hβ (hb.trans (min_le_left _ _)) k⟩⟩
  have b2 : β ≤ ε / 10 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : β ≤ 1 / 96 := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hk : 1 ≤ 2 * (2 ^ k * L₀) := by have := Nat.two_pow_pos k; nlinarith
  obtain ⟨f, h0, hp, l, hl, hf⟩ := string_above (N := N) hN hβ (by linarith) hk (by omega : 1 ≤ 2 * L₀) (by omega : 1 ≤ 2 * L₀)
  refine ⟨f, h0, hp, l, le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _)) hl, hf⟩
  have hE := one_le_cost hN hβ b3
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)

/-- **`SU(3)`.** -/
theorem string_su3 {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∀ k : ℕ,
    (∃ f : L2 (linkHaar 3 (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))), f ≠ 0 ∧ (boxTwistN 3 β (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)).proj f = 0 ∧ ∃ l,
      exp (-((1 + ε) * quarkCost 3 β * ((2 * (2 ^ k * L₀) : ℕ) : ℝ))) * ‖kerOp (linkHaar 3 (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))) (siteKernel 3 (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β)‖ ≤ l ∧
        kerOp _ (siteKernel 3 (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β) f = l • f) ∧
    ∀ f : L2 (linkHaar 3 (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))), f ≠ 0 → (boxTwistN 3 β (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)).proj f = 0 → ∀ l : ℝ, 0 ≤ l →
      kerOp _ (siteKernel 3 (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β) f = l • f →
        l ≤ 16 / 15 * exp (-((1 - ε) * quarkCost 3 β * ((2 * (2 ^ k * L₀) : ℕ) : ℝ))) * ‖kerOp (linkHaar 3 (Fin (2 * (2 ^ k * L₀)) × Fin (2 * L₀) × Fin (2 * L₀))) (siteKernel 3 (sliceSh (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) β)‖ := by
  obtain ⟨β₀, h0, L₀, h3, h⟩ := string_tension hε hε1
  exact ⟨β₀, h0, L₀, h3, h 3 le_rfl⟩

/-- **The angle of the twist, from both sides**: half a quark link for each plaquette of its area, up to `ε`. -/
theorem twist_pinned {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ β, 0 < β → β ≤ β₀ → ∀ k : ℕ,
    ((1 - ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ)) - log 2) / 2 ≤ fluxOff (boxZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) (chargedZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) ∧
      fluxOff (boxZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) (chargedZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)) ≤ ((1 + ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ)) + log (16 / 15)) / 2 := by
  obtain ⟨β₁, h1, hb1, L₀, h3, h⟩ := first_box hε hε1
  refine ⟨min β₁ (min (ε / 10) (1 / 96)), by positivity, L₀, h3, fun N _ hN β hβ hb k => ?_⟩
  have b1 : β ≤ β₁ := hb.trans (min_le_left _ _)
  have b2 : β ≤ ε / 10 := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : β ≤ 1 / 96 := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have b4 : β ≤ 1 / 2 := by linarith
  obtain ⟨-, hbig, hd, hx⟩ := h N hN β hβ b1
  have hL₀ : 2 ≤ L₀ := by omega
  have hv0 := RH.ToricCode.boxDefect_nonneg' N hβ.le hL₀
  obtain ⟨hs, hpur⟩ := charged_slab hβ.le hL₀ hv0 hd (purity_of_defect (N := N) (β := β)) k
  have hx0 : 0 ≤ share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀) := div_nonneg (share_nonneg hβ.le hL₀ _ _ _) (by linarith)
  have hk : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have hE := one_le_cost hN hβ b3
  have e4 : ((1 - ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ))) = 4 ^ k * ((1 - ε) * quarkCost N β * (2 * L₀ ^ 2)) := by
    push_cast
    rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
  have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hpos := charged_pos_box (N := N) hN hβ b4 hk (by omega : 2 ≤ 2 * (2 ^ k * L₀)) (by omega : 2 ≤ 2 * L₀)
  have hup : share N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ exp (-((1 - ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ)))) := by
    calc _ ≤ _ := hs
      _ ≤ 1 * (share N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / (1 - boxDefect N β L₀)) ^ 4 ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 _)
      _ ≤ exp (-((1 - ε) * quarkCost N β * (2 * L₀ ^ 2))) ^ 4 ^ k := by rw [one_mul]; exact pow_le_pow_left₀ hx0 hx _
      _ = _ := by rw [e4, ← exp_nat_mul]; congr 1; push_cast; ring
  have hlog : log 2 ≤ (1 - ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ)) := by rw [e4]; have := log_two_lt_d9; nlinarith
  refine ⟨charged_angle hpos hlog hup, ?_⟩
  have hlow := share_below (N := N) hN hβ b4 hk (by omega : 1 ≤ 2 * (2 ^ k * L₀)) (by omega : 1 ≤ 2 * L₀) (by omega : 1 ≤ 2 * L₀) hd hpur
  have hZ := boxZ_pos' (N := N) (β := β) (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀)
  have hA : (0 : ℝ) ≤ ((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ) := by positivity
  have hcost : (quarkCost N β + 10 * β) * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ)) ≤ (1 + ε) * quarkCost N β * (((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right (by nlinarith) hA
  have h2 : share N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ 1 / 2 := by
    refine hup.trans ((exp_le_exp.2 (neg_le_neg hlog)).trans (le_of_eq ?_))
    rw [exp_neg, exp_log two_pos, one_div]
  clear hup hs hpur hx hx0 hd hbig hlog
  generalize ((2 ^ k * L₀ : ℕ) : ℝ) * ((2 * (2 ^ k * L₀) : ℕ) : ℝ) = A at *
  unfold share at hlow h2
  generalize chargedZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) = f at *
  generalize boxZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) = w at *
  obtain ⟨e, -, -⟩ := fluxOff_eq (Z := w) (F := f) hpos (by rw [div_le_iff₀ hZ] at h2; linarith)
  generalize fluxOff w f = y at *
  have hwf : 0 < w - f := by rw [div_le_iff₀ hZ] at h2; linarith
  have h5 : f / w ≤ f / (w - f) := div_le_div_of_nonneg_left hpos.le hwf (by linarith)
  have h6 : exp (-((1 + ε) * quarkCost N β * A + log (16 / 15))) ≤ exp (-(2 * y)) := by
    rw [e]
    refine le_trans ?_ (hlow.trans h5)
    rw [neg_add, exp_add, exp_neg (log (16 / 15)), exp_log (by norm_num : (0 : ℝ) < 16 / 15), mul_comm]
    have := exp_le_exp.2 (neg_le_neg hcost)
    norm_num; linarith
  rw [exp_le_exp] at h6
  linarith

end RH.ColourClimb

end
