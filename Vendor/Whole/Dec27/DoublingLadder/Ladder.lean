import Vendor.Whole.Dec27.DoublingLadder.Shells
import Vendor.Whole.Dec24.PlaneJoins.CascadeCounts
import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessCount

/-!
# The ladder `ℤ² → D₄ → E₈ → BW₁₆ → BW₃₂`, one step at a time, on the tree's lattices

Tom, 2026-12-27: "Prove the whole ladder", "One theorem for every step from ℤ² to BW₃₂, wired to the tree's lattices".

The tree has five lattices of vectors of length `2, 4, 8, 16, 32`, built in five files by five constructions:

| length | the tree's lattice | built as |
|---|---|---|
| 2 | `RH.CodeDescent.lam 1` | Construction A of `RM(1, 1)`: `ℤ²` |
| 4 | `RH.CodeDescent.lam 2` | Construction A of `RM(1, 2)`: `D₄` |
| 8 | `RH.CodeDescent.lam 3` (`= RH.OpenAIERH.Tensor.cA`) | Construction A of Hamming's code: `E₈` |
| 16 | `RH.PlaneJoins.bw16` | Construction B of `RM(1, 4)` |
| 32 | `RH.BW32Clifford.bwD` | Construction D of `RM(1, 5) ⊂ RM(3, 5)`; the flip carries it to `RH.RootlessRungs.L32rm` |

**`doubling_ladder`**: each is the double (`Step.lean`, `dbl`) of the one before, at every binary digit `k`. Hence:

* the shortest vectors, `4, 24, 240, 4320, 146880` of length `1, 2, 4, 8, 16` (the tree's five counts), are those of `dbl_shell`: the flipped
  shape twice, and the pairs `(u, w)`;
* **every shortest vector has a full frame of partners**: `4, 8, 16, 32` of them on the rungs `2, 4, 8, 16` (`Shells.mates_eq`). This is read
  off the tree's counts, `(2n + 2)|S|` at every step, and the bound `2n`.

**`step_stops`**: at length 64 two digits are not enough. `4e₀` has both digits zero, so it satisfies `InD 6`, and it is too short (`16 < 32`) for the
double of `BW₃₂`. So the hypothesis `m ≤ 4` of the step cannot be dropped; the tower itself goes on (`tower_min`).

Not here: that these lattices are the only ones with these shells, or that they are the densest in their dimension (the tree has that at 8:
`RH.PackingJoins.spherePackingConstant_eight`). The Leech lattice is not on this ladder: 24 is not a power of two.
-/

set_option autoImplicit false

namespace RH.DoublingLadder

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent RH.RootlessRungs RH.PlaneJoins
open RH.BW32Clifford (RMc_mono sum_mul_eq_zero bwD mem_bwD Jhom J_bwD redN_lift_apply)

attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

variable {m : ℕ}

/-! ## 1. The tree's five lattices by their two digits -/

/-- **Construction A**: for `m ≤ 3` the second digit is free, and `lam m` is the rung `m`. -/
theorem mem_lam_iff_InD (hm : m ≤ 3) (v : Fin (2 ^ m) → ℤ) : v ∈ lam m ↔ InD m v := by
  rw [lam_eq]
  exact ⟨fun h => ⟨h, V_top hm _⟩, fun h => h.1⟩

/-- `RM(3, 4)` is the words of even weight. -/
theorem mem_V_three_four (w : Fin (2 ^ 4) → ZMod 2) : w ∈ V 3 4 ↔ ∑ x, w x = 0 := by
  constructor
  · intro h
    have h1 := sum_mul_eq_zero (r := 3) (s := 0) (by norm_num) (mem_V.1 h) (mem_V.1 (V_const (m := 4) 1))
    simp only [mul_one] at h1
    rwa [Equiv.sum_comp (ptEquiv 4).symm w] at h1
  · intro h
    have hd := rm_dual (r := 0) (m := 4) (by norm_num)
    have h3 : rowCode (monGen (4 - 0 - 1) 4) = V 3 4 := rfl
    rw [h3] at hd
    rw [hd, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext j
    have hrow : (fun x => monGen 0 4 j x) ∈ V 0 4 := ⟨Pi.single j 1, by
      funext x
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
    obtain ⟨c, hc⟩ := V_zero_const hrow
    have hc' : ∀ x, monGen 0 4 j x = c := hc
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hc']
    rw [← Finset.mul_sum, h, mul_zero]

/-- A square is its first digit, modulo 4. -/
theorem sq_digit (z : ℤ) : (4 : ℤ) ∣ z * z - (((z : ZMod 2)).val : ℤ) := by
  obtain ⟨q, r, hr, rfl⟩ := digits z
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases hr with rfl | rfl
  · have : ((2 * q + 0 : ℤ) : ZMod 2) = 0 := by push_cast; rw [h2]; ring
    rw [this, ZMod.val_zero]
    exact ⟨q * q, by push_cast; ring⟩
  · have : ((2 * q + 1 : ℤ) : ZMod 2) = 1 := by push_cast; rw [h2]; ring
    rw [this, ZMod.val_one]
    exact ⟨q * q + q, by push_cast; ring⟩

/-- Construction B on `lam 4`: the coordinate sum is divisible by 4 exactly when the second digit has even weight. -/
theorem mem_sumFour_lam_four (v : Fin (2 ^ 4) → ℤ) : v ∈ sumFour (lam 4) ↔ InD 4 v := by
  have h4 : v ∈ lam 4 ↔ b0 v ∈ V 1 4 := by
    rw [lam_eq]
    rfl
  rw [mem_sumFour, h4, InD, and_congr_right_iff]
  intro h0
  rw [mem_V_three_four]
  have hdot : (4 : ℤ) ∣ v ⬝ᵥ v := (lam_even 4 (by norm_num)).2 v (h4.2 h0)
  have hsq : (4 : ℤ) ∣ v ⬝ᵥ v - ∑ x, (((v x : ZMod 2)).val : ℤ) := by
    rw [dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun x _ => sq_digit (v x)
  have hs : ∑ x, v x = ∑ x, (((v x : ZMod 2)).val : ℤ) + 2 * ∑ x, v x / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => eq_digit_add (v x)
  have hb : ∑ x, b1 v x = ((∑ x, v x / 2 : ℤ) : ZMod 2) := by
    rw [Int.cast_sum]
    rfl
  have h2 : ((∑ x, v x / 2 : ℤ) : ZMod 2) = 0 ↔ (2 : ℤ) ∣ ∑ x, v x / 2 := by
    exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd (∑ x, v x / 2) 2
  rw [hb, h2, hs]
  generalize ∑ x, v x / 2 = Q
  generalize ∑ x, (((v x : ZMod 2)).val : ℤ) = R at hsq ⊢
  generalize v ⬝ᵥ v = D at hdot hsq
  omega

/-- **Construction B at 16**: the tree's `bw16` is the rung 4. -/
theorem mem_bw16_iff_InD (v : Fin 16 → ℤ) : v ∈ bw16 ↔ InD 4 v := by
  rw [bw16_eq_lam]
  exact mem_sumFour_lam_four v

/-- `lift a + 2e` has first digit `a` and second digit `e mod 2`. -/
theorem InD_lift {a : Fin (2 ^ m) → ZMod 2} {e : Fin (2 ^ m) → ℤ} (ha : a ∈ V 1 m) (he : redN (2 ^ m) e ∈ V 3 m) :
    InD m (lift a + (2 : ℤ) • e) := by
  have hx : ∀ x, (lift a + (2 : ℤ) • e) x = ((a x).val : ℤ) + 2 * e x := fun x => rfl
  have h0 : b0 (lift a + (2 : ℤ) • e) = a := by
    funext x
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hl : ((((a x).val : ℤ)) : ZMod 2) = a x := redN_lift_apply a x
    show (((lift a + (2 : ℤ) • e) x : ℤ) : ZMod 2) = a x
    rw [hx, Int.cast_add, Int.cast_mul, hl]
    push_cast
    rw [h2, zero_mul, add_zero]
  have h1 : b1 (lift a + (2 : ℤ) • e) = redN (2 ^ m) e := by
    funext x
    show (((lift a + (2 : ℤ) • e) x / 2 : ℤ) : ZMod 2) = ((e x : ℤ) : ZMod 2)
    have : (lift a + (2 : ℤ) • e) x / 2 = e x := by
      have hlt := ZMod.val_lt (a x)
      rw [hx]
      omega
    rw [this]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact ha
  · rw [h1]
    exact he

/-- Every vector of the rung is `lift a + 2e` with `a ∈ RM(1, m)` and `e mod 2 ∈ RM(3, m)`: the rung is Construction D. -/
theorem InD_split {v : Fin (2 ^ m) → ℤ} (h : InD m v) :
    ∃ a ∈ V 1 m, ∃ e : Fin (2 ^ m) → ℤ, redN (2 ^ m) e ∈ V 3 m ∧ v = lift a + (2 : ℤ) • e :=
  ⟨b0 v, h.1, fun x => v x / 2, h.2, funext fun x => eq_digit_add (v x)⟩

/-- **Construction D at 32**: the tree's `bwD` is the rung 5. -/
theorem mem_bwD_iff_InD (v : Fin 32 → ℤ) : v ∈ bwD ↔ InD 5 v := by
  rw [mem_bwD]
  constructor
  · rintro ⟨a, ha, e, he, rfl⟩
    exact InD_lift (m := 5) ha he
  · intro h
    exact InD_split (m := 5) h

/-- At length 32 the flip is the tree's `J_k`. -/
theorem flipJ_eq_Jhom (k : Fin 5) : flipJ (m := 5) k = Jhom k :=
  AddMonoidHom.ext fun v => funext fun x => (RH.BW32Clifford.J_apply k v x).symm

/-! ## 2. The four steps -/

/-- **`ℤ²` doubled is `D₄`.** -/
theorem dbl_lam_one (k : Fin 1) : dbl (m := 1) k (lam 1) = lam 2 :=
  AddSubgroup.ext fun v => (step (by norm_num) k (mem_lam_iff_InD (by norm_num)) v).trans (mem_lam_iff_InD (m := 2) (by norm_num) v).symm

/-- **`D₄` doubled is `E₈`.** -/
theorem dbl_lam_two (k : Fin 2) : dbl (m := 2) k (lam 2) = lam 3 :=
  AddSubgroup.ext fun v => (step (by norm_num) k (mem_lam_iff_InD (by norm_num)) v).trans (mem_lam_iff_InD (m := 3) (by norm_num) v).symm

/-- **`E₈` doubled is `BW₁₆`.** -/
theorem dbl_lam_three (k : Fin 3) : dbl (m := 3) k (lam 3) = bw16 :=
  AddSubgroup.ext fun v => (step (by norm_num) k (mem_lam_iff_InD (by norm_num)) v).trans (mem_bw16_iff_InD v).symm

/-- **`BW₁₆` doubled is `BW₃₂`.** -/
theorem dbl_bw16 (k : Fin 4) : dbl (m := 4) k bw16 = bwD :=
  AddSubgroup.ext fun v => (step (by norm_num) k mem_bw16_iff_InD v).trans (mem_bwD_iff_InD v).symm

/-- **The floors of the tower are the tree's lattices.** -/
theorem tower_eq : tower 0 = lam 1 ∧ tower 1 = lam 2 ∧ tower 2 = lam 3 ∧ tower 3 = bw16 ∧ tower 4 = bwD := by
  have h0 : tower 0 = lam 1 := AddSubgroup.ext fun v => ⟨fun _ => lam_one_top v, fun _ => AddSubgroup.mem_top v⟩
  have h1 : tower 1 = lam 2 := by
    show dbl (0 : Fin 1) (tower 0) = _
    rw [h0]
    exact dbl_lam_one 0
  have h2 : tower 2 = lam 3 := by
    show dbl (0 : Fin 2) (tower 1) = _
    rw [h1]
    exact dbl_lam_two 0
  have h3 : tower 3 = bw16 := by
    show dbl (0 : Fin 3) (tower 2) = _
    rw [h2]
    exact dbl_lam_three 0
  refine ⟨h0, h1, h2, h3, ?_⟩
  show dbl (0 : Fin 4) (tower 3) = _
  rw [h3]
  exact dbl_bw16 0

/-! ## 3. The shells and the frames -/

/-- The flip maps every rung into itself, at every digit. -/
theorem flipJ_InD (k : Fin m) {v : Fin (2 ^ m) → ℤ} (h : InD m v) : InD m (flipJ k v) :=
  ⟨V_mono (by norm_num) (flipJ_fwd k h).1, V_mono (by norm_num) (flipJ_fwd k h).2⟩

/-- **146880 vectors of length 16 in `BW₃₂`**: the tree's count for `L32rm`, carried back by the flip. -/
theorem bwD_min_ncard : {v : Fin 32 → ℤ | v ∈ bwD ∧ v ⬝ᵥ v = 16}.ncard = 146880 := by
  rw [← RH.RootlessCount.rm_shell_ncard, ← Set.ncard_image_of_injective _ (flipJ_injective (m := 5) 0)]
  congr 1
  ext z
  constructor
  · rintro ⟨v, ⟨hv, hn⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [flipJ_eq_Jhom, ← J_bwD 0]
      exact ⟨v, hv, rfl⟩
    · have h := flipJ_dot (m := 5) 0 v v
      rw [hn] at h
      exact h
  · rintro ⟨hz, hn⟩
    rw [← J_bwD 0] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    refine ⟨v, ⟨hv, ?_⟩, by rw [flipJ_eq_Jhom]⟩
    have h := flipJ_dot (m := 5) 0 v v
    rw [flipJ_eq_Jhom] at h
    have h' : 2 * (v ⬝ᵥ v) = 32 := h.symm.trans hn
    omega

/-- The frames of one step, from the two counts. -/
theorem frames_full {k : Fin m} {L : AddSubgroup (Fin (2 ^ m) → ℤ)} {L' : AddSubgroup (Fin (2 ^ (m + 1)) → ℤ)} {μ μ' : ℤ} {N N' : ℕ}
    (hL : ∀ v, v ∈ L ↔ InD m v) (hd : dbl k L = L') (h0 : 0 < μ) (hμ' : μ' = 2 * μ) (hmin : ∀ x ∈ L, x ≠ 0 → μ ≤ x ⬝ᵥ x)
    (hN : {y | y ∈ L ∧ y ⬝ᵥ y = μ}.ncard = N) (hN' : {y | y ∈ L' ∧ y ⬝ᵥ y = μ'}.ncard = N') (h : N' = (2 * 2 ^ m + 2) * N) :
    ∀ u ∈ L, u ⬝ᵥ u = μ → (mates k L μ u).ncard = 2 * 2 ^ m := by
  subst hd hμ' hN hN'
  exact mates_eq h0 (fun x hx => (hL _).2 (flipJ_InD k ((hL x).1 hx))) hmin h

/-- **Two digits are not enough at 64**: `4e₀` satisfies `InD 6` and is too short for the double of `BW₃₂`. -/
theorem step_stops : ∃ v : Fin (2 ^ 6) → ℤ, InD 6 v ∧ v ∉ tower 5 := by
  have hz : ∀ x, (Pi.single (0 : Fin (2 ^ 6)) (4 : ℤ) : Fin (2 ^ 6) → ℤ) x = 0 ∨ (Pi.single (0 : Fin (2 ^ 6)) (4 : ℤ) : Fin (2 ^ 6) → ℤ) x = 4 := by
    intro x
    by_cases h : x = 0
    · right
      rw [h, Pi.single_eq_same]
    · left
      exact Pi.single_eq_of_ne h _
  refine ⟨Pi.single 0 4, ⟨?_, ?_⟩, fun h => ?_⟩
  · have : b0 (Pi.single (0 : Fin (2 ^ 6)) (4 : ℤ)) = 0 := by
      funext x
      rcases hz x with h | h
      · exact (congrArg (fun z : ℤ => ((z : ℤ) : ZMod 2)) h).trans (show ((0 : ℤ) : ZMod 2) = 0 by decide)
      · exact (congrArg (fun z : ℤ => ((z : ℤ) : ZMod 2)) h).trans (show ((4 : ℤ) : ZMod 2) = 0 by decide)
    rw [this]
    exact zero_mem _
  · have : b1 (Pi.single (0 : Fin (2 ^ 6)) (4 : ℤ)) = 0 := by
      funext x
      rcases hz x with h | h
      · exact (congrArg (fun z : ℤ => ((z / 2 : ℤ) : ZMod 2)) h).trans (show ((0 / 2 : ℤ) : ZMod 2) = 0 by decide)
      · exact (congrArg (fun z : ℤ => ((z / 2 : ℤ) : ZMod 2)) h).trans (show ((4 / 2 : ℤ) : ZMod 2) = 0 by decide)
    rw [this]
    exact zero_mem _
  · have hne : (Pi.single (0 : Fin (2 ^ 6)) (4 : ℤ) : Fin (2 ^ 6) → ℤ) ≠ 0 := fun h0 => by
      have := congrFun h0 0
      rw [Pi.single_eq_same] at this
      norm_num at this
    have h5 := tower_min 5 _ h hne
    rw [single_dotProduct, Pi.single_eq_same] at h5
    norm_num at h5

/-! ## 4. The ladder -/

/-- **The doubling ladder `ℤ² → D₄ → E₈ → BW₁₆ → BW₃₂` on the tree's lattices.** With
`dbl k L = {v : lo v ∈ L, hi v ∈ L, lo v − hi v ∈ J_k L}`, `J_k² = 2`:

1. each lattice is the double of the one before, at every digit, from `lam 1 = ℤ²`; `lam 3` is the tree's `E₈`; and the flip carries the last to `L32rm`;
2. the flip: twice it is twice the vector, and it doubles the form;
3. the shortest vectors: none shorter than `1, 2, 4, 8, 16`, and `4, 24, 240, 4320, 146880` of them;
4. each shortest vector `u` has a full frame of partners `w` with `u − w` flipped: `4, 8, 16, 32`. -/
theorem doubling_ladder :
    ((∀ v, v ∈ lam 1) ∧ (∀ k, dbl (m := 1) k (lam 1) = lam 2) ∧ (∀ k, dbl (m := 2) k (lam 2) = lam 3) ∧
      (∀ k, dbl (m := 3) k (lam 3) = bw16) ∧ (∀ k, dbl (m := 4) k bw16 = bwD) ∧ lam 3 = cA ∧
      ∀ k, bwD.map (flipJ (m := 5) k) = L32rm) ∧
    ((∀ (m : ℕ) (k : Fin m) (v : Fin (2 ^ m) → ℤ), flipJ k (flipJ k v) = (2 : ℤ) • v) ∧
      ∀ (m : ℕ) (k : Fin m) (u v : Fin (2 ^ m) → ℤ), flipJ k u ⬝ᵥ flipJ k v = 2 * (u ⬝ᵥ v)) ∧
    (((∀ v ∈ lam 1, v ≠ 0 → 1 ≤ v ⬝ᵥ v) ∧ (∀ v ∈ lam 2, v ≠ 0 → 2 ≤ v ⬝ᵥ v) ∧ (∀ v ∈ lam 3, v ≠ 0 → 4 ≤ v ⬝ᵥ v) ∧
        (∀ v ∈ bw16, v ≠ 0 → 8 ≤ v ⬝ᵥ v) ∧ ∀ v ∈ bwD, v ≠ 0 → 16 ≤ v ⬝ᵥ v) ∧
      {v | v ∈ lam 1 ∧ v ⬝ᵥ v = 1}.ncard = 4 ∧ {v | v ∈ lam 2 ∧ v ⬝ᵥ v = 2}.ncard = 24 ∧
      {v | v ∈ lam 3 ∧ v ⬝ᵥ v = 4}.ncard = 240 ∧ {v | v ∈ bw16 ∧ v ⬝ᵥ v = 8}.ncard = 4320 ∧
      {v | v ∈ bwD ∧ v ⬝ᵥ v = 16}.ncard = 146880) ∧
    ((∀ k, ∀ u ∈ lam 1, u ⬝ᵥ u = 1 → (mates (m := 1) k (lam 1) 1 u).ncard = 4) ∧
      (∀ k, ∀ u ∈ lam 2, u ⬝ᵥ u = 2 → (mates (m := 2) k (lam 2) 2 u).ncard = 8) ∧
      (∀ k, ∀ u ∈ lam 3, u ⬝ᵥ u = 4 → (mates (m := 3) k (lam 3) 4 u).ncard = 16) ∧
      ∀ k, ∀ u ∈ bw16, u ⬝ᵥ u = 8 → (mates (m := 4) k bw16 8 u).ncard = 32) := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := tower_eq
  have m0 : ∀ v ∈ lam 1, v ≠ 0 → (1 : ℤ) ≤ v ⬝ᵥ v := by rw [← t0]; exact tower_min 0
  have m1 : ∀ v ∈ lam 2, v ≠ 0 → (2 : ℤ) ≤ v ⬝ᵥ v := by rw [← t1]; exact tower_min 1
  have m2 : ∀ v ∈ lam 3, v ≠ 0 → (4 : ℤ) ≤ v ⬝ᵥ v := by rw [← t2]; exact tower_min 2
  have m3 : ∀ v ∈ bw16, v ≠ 0 → (8 : ℤ) ≤ v ⬝ᵥ v := by rw [← t3]; exact tower_min 3
  have m4 : ∀ v ∈ bwD, v ≠ 0 → (16 : ℤ) ≤ v ⬝ᵥ v := by rw [← t4]; exact tower_min 4
  obtain ⟨-, c1, c2, c3⟩ := units_tower
  refine ⟨⟨lam_one_top, dbl_lam_one, dbl_lam_two, dbl_lam_three, dbl_bw16, lam_three, fun k => ?_⟩,
    ⟨fun _ => flipJ_flipJ, fun _ => flipJ_dot⟩, ⟨⟨m0, m1, m2, m3, m4⟩, c1, c2, c3, bw16_min_ncard, bwD_min_ncard⟩,
    fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [flipJ_eq_Jhom]
    exact J_bwD k
  · exact frames_full (mem_lam_iff_InD (by norm_num)) (dbl_lam_one k) (by norm_num) (by norm_num) m0 c1 c2 (by norm_num)
  · exact frames_full (mem_lam_iff_InD (by norm_num)) (dbl_lam_two k) (by norm_num) (by norm_num) m1 c2 c3 (by norm_num)
  · exact frames_full (mem_lam_iff_InD (by norm_num)) (dbl_lam_three k) (by norm_num) (by norm_num) m2 c3 bw16_min_ncard (by norm_num)
  · exact frames_full mem_bw16_iff_InD (dbl_bw16 k) (by norm_num) (by norm_num) m3 bw16_min_ncard bwD_min_ncard (by norm_num)

end RH.DoublingLadder
