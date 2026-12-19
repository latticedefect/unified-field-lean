import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessWords

/-!
# The 146880 norm-4 vectors of the rootless rank-32 lattices

`RH.RootlessRungs` glues the record's two rank-32 codes, `RM(2, 5)` and `QR(31)`, into rootless even unimodular
lattices `L = 2Λ₀ ∪ (𝟙 + 2Λ₀)` (`L32rm`, `L32qr`, form `⅛ x·y`). Here their norm-4 vectors (`z·z = 32`) are counted:
146880 in each (`rm_shell_ncard`, `qr_shell_ncard`), the `q²` coefficient of `Θ_BW` (`rm_theta_two`, `qr_theta_two`).

The vectors fall into three shells, as Leech's 196560 do (`RH.LeechLattice.leechMin_ncard`):
* `(±1³²)`, one per codeword: `−1` on the word (`oneVec`, `2¹⁶ = 65536`);
* `(±4², 0³⁰)` (`fourVec`, `4·C(32, 2) = 1984`);
* `(±2⁸, 0²⁴)`, on a weight-8 word with an even set of minus signs (`octVec`, `620 · 2⁷ = 79360`).

The count is generic (`shell_ncard`): a self-dual doubly-even code of length 32, minimum weight 8, with 620 words of
weight 8, given by 16 rows with a right inverse. The 620 are the kernel's chunk counts of `RH.RootlessCount`'s
`rm_w8_c`, `qr_w8_c` (`rm_w8`, `qr_w8`).
-/

set_option autoImplicit false

namespace RH.RootlessCount

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.RootlessRungs

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

/-! ## 1. From the kernel's chunks to the weight-8 words -/

theorem countR_spec (P : ℕ → Bool) (j a : ℕ) :
    countR P j a = ∑ i ∈ range (2 ^ j), if P (a + i) then 1 else 0 := by
  induction j generalizing a with
  | zero => simp only [countR, pow_zero, Finset.sum_range_one, add_zero]
  | succ j ih =>
    simp only [countR]
    rw [ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc]

theorem countR_split (P : ℕ → Bool) (j : ℕ) : ∀ i a : ℕ,
    countR P (j + i) a = ∑ c ∈ range (2 ^ i), countR P j (a + 2 ^ j * c)
  | 0, a => by simp
  | i + 1, a => by
    rw [← add_assoc]
    simp only [countR]
    rw [countR_split P j i a, countR_split P j i (a + 2 ^ (j + i)), pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ring

/-- The count over `2¹⁶` numbers is the sum of the sixteen chunks of 4096. -/
theorem countR_sixteen (P : ℕ → Bool) : countR P 16 0 =
    countR P 12 (4096 * 0) + countR P 12 (4096 * 1) + countR P 12 (4096 * 2) + countR P 12 (4096 * 3) +
    countR P 12 (4096 * 4) + countR P 12 (4096 * 5) + countR P 12 (4096 * 6) + countR P 12 (4096 * 7) +
    countR P 12 (4096 * 8) + countR P 12 (4096 * 9) + countR P 12 (4096 * 10) + countR P 12 (4096 * 11) +
    countR P 12 (4096 * 12) + countR P 12 (4096 * 13) + countR P 12 (4096 * 14) + countR P 12 (4096 * 15) := by
  rw [show (16 : ℕ) = 12 + 4 from rfl, countR_split]
  simp [Finset.sum_range_succ]

/-- The bits of `a` as a number below `2¹⁶`. -/
def natOf (a : Fin 16 → ZMod 2) : Fin (2 ^ 16) :=
  finFunctionFinEquiv (fun j => (⟨(a j).val, ZMod.val_lt (a j)⟩ : Fin 2))

theorem vecNat_natOf (a : Fin 16 → ZMod 2) : vecNat (natOf a : ℕ) = a := by
  funext j
  have h := finFunctionFinEquiv_symm_apply_val (natOf a) j
  rw [natOf, Equiv.symm_apply_apply] at h
  show (((natOf a : ℕ) / 2 ^ (j : ℕ) % 2 : ℕ) : ZMod 2) = a j
  rw [natOf, ← h]
  exact ZMod.natCast_zmod_val (a j)

theorem natOf_bijective : Function.Bijective natOf := by
  have hinj : Function.Injective natOf := fun a b h => by
    rw [← vecNat_natOf a, ← vecNat_natOf b, h]
  exact (Fintype.bijective_iff_injective_and_card natOf).2 ⟨hinj, by simp [ZMod.card]⟩

theorem sum_fun_eq_range (f : (Fin 16 → ZMod 2) → ℕ) :
    ∑ v, f v = ∑ k ∈ range (2 ^ 16), f (vecNat k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (vecNat k))]
  exact Fintype.sum_bijective natOf natOf_bijective f (fun x => f (vecNat x)) fun a => by
    show f a = f (vecNat (natOf a : ℕ))
    rw [vecNat_natOf]

theorem wt_vecNat (g : Fin 16 → ℕ) (k : ℕ) : wt (vecNat k ᵥ* Gm g) = (setBits (wordOfF 16 g k)).length := by
  rw [wt_eq_sum_val, setBits, ← card_filter_range, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Gm, vecMul_mask_eq]
  cases (wordOfF 16 g k).testBit x <;> simp [b2z]

/-- The number of weight-8 words of the code spanned by a mask basis is the kernel's count. -/
theorem count_w8 (g : Fin 16 → ℕ) :
    (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm g) = 8).card = countR (isW8 g) 16 0 := by
  rw [Finset.card_filter, countR_spec, sum_fun_eq_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wt_vecNat, zero_add]
  simp only [isW8, beq_iff_eq]

/-- **`RM(2, 5)` has 620 words of weight 8.** -/
theorem rm_w8 : (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm rmMasksF) = 8).card = 620 := by
  rw [count_w8, countR_sixteen, rm_w8_0, rm_w8_1, rm_w8_2, rm_w8_3, rm_w8_4, rm_w8_5, rm_w8_6, rm_w8_7, rm_w8_8,
    rm_w8_9, rm_w8_10, rm_w8_11, rm_w8_12, rm_w8_13, rm_w8_14, rm_w8_15]

/-- **`QR(31)` has 620 words of weight 8.** -/
theorem qr_w8 : (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm qrBasisF) = 8).card = 620 := by
  rw [count_w8, countR_sixteen, qr_w8_0, qr_w8_1, qr_w8_2, qr_w8_3, qr_w8_4, qr_w8_5, qr_w8_6, qr_w8_7, qr_w8_8,
    qr_w8_9, qr_w8_10, qr_w8_11, qr_w8_12, qr_w8_13, qr_w8_14, qr_w8_15]

/-! ## 2. The three shells, for any self-dual doubly-even code of minimum weight 8 -/

theorem z2cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- The code `G` and the lattice `A`: `A` is Construction A of `G`, self-dual and doubly even, minimum weight 8. -/
structure CodeData (G : Matrix (Fin 16) (Fin 32) (ZMod 2)) (A : AddSubgroup (Fin 32 → ℤ)) : Prop where
  mem : ∀ y, y ∈ A ↔ redN 32 y ∈ rowCode G
  sde : SelfDualEven A
  min8 : ∀ y ∈ A, redN 32 y ≠ 0 → 8 ≤ wt (redN 32 y)

section Shells

variable (G : Matrix (Fin 16) (Fin 32) (ZMod 2))

/-- Shape `(±1³²)`: `−1` on the word `v G`. -/
def oneVec (v : Fin 16 → ZMod 2) : Fin 32 → ℤ := fun i => if (v ᵥ* G) i = 0 then 1 else -1

/-- Shape `(±4², 0³⁰)`: `±4` at `i < j`. -/
def fourVec (p : {q : Fin 32 × Fin 32 × Bool × Bool // q.1 < q.2.1}) : Fin 32 → ℤ :=
  Pi.single p.1.1 (if p.1.2.2.1 then 4 else -4) + Pi.single p.1.2.1 (if p.1.2.2.2 then 4 else -4)

/-- A message `v` whose word `v G` has weight 8, and a sign word `s ≤ v G` of even weight. -/
abbrev OctSign := {p : (Fin 16 → ZMod 2) × (Fin 32 → ZMod 2) //
  wt (p.1 ᵥ* G) = 8 ∧ (∀ i, (p.1 ᵥ* G) i = 0 → p.2 i = 0) ∧ Even (wt p.2)}

/-- Shape `(±2⁸, 0²⁴)`: `±2` on the word `v G`, `−` where `s = 1`. -/
def octVec (p : OctSign G) : Fin 32 → ℤ := fun i =>
  if (p.1.1 ᵥ* G) i = 0 then 0 else if p.1.2 i = 0 then 2 else -2

variable {G} {A : AddSubgroup (Fin 32 → ℤ)} {h1 : onesV 32 ∈ sumFour A}

theorem single_two_mem32 (hA : SelfDualEven A) (i : Fin 32) (b : Bool) :
    (Pi.single i (if b then 2 else -2) : Fin 32 → ℤ) ∈ A := by
  cases b
  · have : (Pi.single i (-2) : Fin 32 → ℤ) = -Pi.single i 2 := by rw [Pi.single_neg]
    simp only [Bool.false_eq_true, if_false]
    rw [this]
    exact neg_mem (two_single_mem' hA i)
  · simpa using two_single_mem' hA i

theorem oneVec_mem (hD : CodeData G A) (v : Fin 16 → ZMod 2) :
    oneVec G v ∈ glueL A h1 ∧ oneVec G v ⬝ᵥ oneVec G v = 32 := by
  have hc : v ᵥ* G ∈ rowCode G := ⟨v, rfl⟩
  let y : Fin 32 → ℤ := fun i => -(((v ᵥ* G) i).val : ℤ)
  have hred : redN 32 y = v ᵥ* G := by
    funext i
    rw [redN_apply]
    simp only [y]
    rcases z2cases ((v ᵥ* G) i) with h | h <;> rw [h] <;> decide
  have hlift : lift (v ᵥ* G) ∈ A := (hD.mem _).2 (by rw [redN_lift]; exact hc)
  have hsum : ∑ i, y i = -(lift (v ᵥ* G) ⬝ᵥ lift (v ᵥ* G)) := by
    simp only [y, lift, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases z2cases ((v ᵥ* G) i) with h | h <;> simp [h]
  have hy : y ∈ sumFour A :=
    ⟨(hD.mem y).2 (by rw [hred]; exact hc), by rw [hsum]; exact dvd_neg.2 (hD.sde.even _ hlift)⟩
  have hz : oneVec G v = glV y := by
    funext i
    simp only [oneVec, glV, y]
    rcases z2cases ((v ᵥ* G) i) with h | h <;> simp [h]
  refine ⟨⟨y, hy, Or.inr hz⟩, ?_⟩
  have e : ∀ i, oneVec G v i * oneVec G v i = 1 := fun i => by
    unfold oneVec
    split_ifs <;> norm_num
  rw [dotProduct, Finset.sum_congr rfl fun i _ => e i]
  simp

theorem fourVec_mem (hD : CodeData G A) (p : {q : Fin 32 × Fin 32 × Bool × Bool // q.1 < q.2.1}) :
    fourVec p ∈ glueL A h1 ∧ fourVec p ⬝ᵥ fourVec p = 32 := by
  obtain ⟨⟨i, j, a, b⟩, hij⟩ := p
  have hne : i ≠ j := ne_of_lt hij
  let y : Fin 32 → ℤ := Pi.single i (if a then 2 else -2) + Pi.single j (if b then 2 else -2)
  have h1' : fourVec ⟨(i, j, a, b), hij⟩ = dblV y := by
    funext l
    simp only [fourVec, dblV, y, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp_all
  have hy : y ∈ sumFour A := by
    refine ⟨add_mem (single_two_mem32 hD.sde i a) (single_two_mem32 hD.sde j b), ?_⟩
    simp only [y, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
    cases a <;> cases b <;> decide
  refine ⟨⟨y, hy, Or.inl h1'⟩, ?_⟩
  have hf' : fourVec ⟨(i, j, a, b), hij⟩ =
      Pi.single i (if a then (4 : ℤ) else -4) + Pi.single j (if b then 4 else -4) := rfl
  have hfi : fourVec ⟨(i, j, a, b), hij⟩ i = if a then 4 else -4 := by
    rw [hf', Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
  have hfj : fourVec ⟨(i, j, a, b), hij⟩ j = if b then 4 else -4 := by
    rw [hf', Pi.add_apply, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, zero_add]
  have h0 : ∀ l, l ≠ i ∧ l ≠ j → fourVec ⟨(i, j, a, b), hij⟩ l * fourVec ⟨(i, j, a, b), hij⟩ l = 0 := by
    rintro l ⟨hli, hlj⟩
    rw [hf', Pi.add_apply, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
    simp
  rw [dotProduct, Fintype.sum_eq_add i j hne h0, hfi, hfj]
  cases a <;> cases b <;> decide

theorem octVec_mem (hD : CodeData G A) (p : OctSign G) : octVec G p ∈ glueL A h1 ∧ octVec G p ⬝ᵥ octVec G p = 32 := by
  obtain ⟨⟨v, s⟩, hwt, hsw, hev⟩ := p
  have hw : v ᵥ* G ∈ rowCode G := ⟨v, rfl⟩
  let y : Fin 32 → ℤ := fun i => (((v ᵥ* G) i).val : ℤ) - 2 * ((s i).val : ℤ)
  have hred : redN 32 y = v ᵥ* G := by
    funext i
    rw [redN_apply]
    simp only [y]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero, ZMod.natCast_zmod_val]
  have hsum : ∑ i, y i = 8 - 2 * (wt s : ℤ) := by
    simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← wt_eq_sum_val, ← wt_eq_sum_val, hwt]
    norm_num
  have hy : y ∈ sumFour A := by
    refine ⟨(hD.mem y).2 (by rw [hred]; exact hw), ?_⟩
    rw [hsum]
    obtain ⟨t, ht⟩ := hev
    rw [ht]
    push_cast
    exact ⟨2 - t, by ring⟩
  have h1' : octVec G ⟨(v, s), hwt, hsw, hev⟩ = dblV y := by
    funext i
    simp only [octVec, dblV, y]
    rcases z2cases ((v ᵥ* G) i) with h | h
    · have hs0 : s i = 0 := hsw i h
      simp [h, hs0]
    · rcases z2cases (s i) with h' | h' <;> simp [h, h']
  refine ⟨⟨y, hy, Or.inl h1'⟩, ?_⟩
  have e : ∀ i, octVec G ⟨(v, s), hwt, hsw, hev⟩ i * octVec G ⟨(v, s), hwt, hsw, hev⟩ i =
      4 * (((v ᵥ* G) i).val : ℤ) := fun i => by
    unfold octVec
    rcases z2cases ((v ᵥ* G) i) with h | h <;> simp only [h] <;> split_ifs <;> simp_all
  rw [dotProduct, Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, ← Nat.cast_sum, ← wt_eq_sum_val, hwt]
  norm_num

/-- **Every norm-4 vector of the glued lattice is in one of the three shells.** -/
theorem shell_cases (hD : CodeData G A) {z : Fin 32 → ℤ} (hz : z ∈ glueL A h1) (h32 : z ⬝ᵥ z = 32) :
    (∃ v, oneVec G v = z) ∨ (∃ p, fourVec p = z) ∨ (∃ p, octVec G p = z) := by
  obtain ⟨y, ⟨hyA, hy4⟩, rfl | rfl⟩ := hz
  · right
    have hy8 : y ⬝ᵥ y = 8 := by
      rw [dblV_dot, dot_dblV] at h32
      linarith
    have hw : redN 32 y ∈ rowCode G := (hD.mem y).1 hyA
    have hred : ∀ i, redN 32 y i = ((y i : ℤ) : ZMod 2) := fun i => rfl
    by_cases hw0 : redN 32 y = 0
    · left
      have hev2 : ∀ i, (2 : ℤ) ∣ y i := fun i => by
        have h := congrFun hw0 i
        rw [hred, Pi.zero_apply] at h
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
      obtain ⟨u, hu⟩ : ∃ u : Fin 32 → ℤ, ∀ i, y i = 2 * u i := ⟨fun i => y i / 2, fun i =>
        (Int.mul_ediv_cancel' (hev2 i)).symm⟩
      have huu : ∑ i, u i * u i = 2 := by
        have e : y ⬝ᵥ y = 4 * ∑ i, u i * u i := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hu i]; ring
        linarith
      have hunn : ∀ i, 0 ≤ u i * u i := fun i => mul_self_nonneg _
      have hule : ∀ i, u i * u i ≤ 2 := fun i => by
        rw [← huu]
        exact Finset.single_le_sum (fun j _ => hunn j) (Finset.mem_univ i)
      have hu1 : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1 := fun i => by
        have h1 := hule i
        have h2 : -1 ≤ u i ∧ u i ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        omega
      have hsq : ∀ i, u i * u i = if u i = 0 then 0 else 1 := fun i => by
        rcases hu1 i with h | h | h <;> simp [h]
      have hcard : (Finset.univ.filter fun i => u i ≠ 0).card = 2 := by
        have : ∑ i, u i * u i = ((Finset.univ.filter fun i => u i ≠ 0).card : ℤ) := by
          rw [Finset.sum_congr rfl fun i _ => hsq i, Finset.card_filter]
          push_cast
          exact Finset.sum_congr rfl fun i _ => by by_cases h : u i = 0 <;> simp [h]
        omega
      obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.1 hcard
      have hui : u i ≠ 0 := by
        have : i ∈ Finset.univ.filter fun i => u i ≠ 0 := by rw [hset]; simp
        simpa using this
      have huj : u j ≠ 0 := by
        have : j ∈ Finset.univ.filter fun i => u i ≠ 0 := by rw [hset]; simp
        simpa using this
      have hul : ∀ l, l ≠ i → l ≠ j → u l = 0 := fun l hli hlj => by
        by_contra h
        have : l ∈ Finset.univ.filter fun i => u i ≠ 0 := by simpa using h
        rw [hset] at this
        simp [hli, hlj] at this
      have key : ∀ (a b : Fin 32) (hab : a < b), a ≠ b → u a ≠ 0 → u b ≠ 0 → (∀ l, l ≠ a → l ≠ b → u l = 0) →
          fourVec ⟨(a, b, decide (u a = 1), decide (u b = 1)), hab⟩ = dblV y := by
        intro a b hab hne hua hub hul'
        funext l
        simp only [fourVec, dblV, Pi.add_apply, hu l]
        by_cases hla : l = a
        · subst hla
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hne]
          rcases hu1 l with h | h | h
          · exact absurd h hua
          · simp [h]
          · simp [h]
        · by_cases hlb : l = b
          · subst hlb
            rw [Pi.single_eq_of_ne hla, Pi.single_eq_same]
            rcases hu1 l with h | h | h
            · exact absurd h hub
            · simp [h]
            · simp [h]
          · rw [Pi.single_eq_of_ne hla, Pi.single_eq_of_ne hlb, hul' l hla hlb]
            simp
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨_, key i j hlt hij hui huj hul⟩
      · exact ⟨_, key j i hlt hij.symm huj hui fun l h1 h2 => hul l h2 h1⟩
    · right
      have hwt : wt (redN 32 y) = 8 := by
        have h8 := hD.min8 y hyA hw0
        have hle := wt_le_dot y
        rw [hy8] at hle
        omega
      obtain ⟨v, hv⟩ := hw
      have hv' : v ᵥ* G = redN 32 y := hv
      have hu0 : ∀ i, 0 ≤ y i * y i - ((redN 32 y i).val : ℤ) := fun i => by
        rcases z2cases (redN 32 y i) with h | h
        · rw [h]
          simp only [RH.LeechLattice.val_zero2, Nat.cast_zero, sub_zero]
          exact mul_self_nonneg _
        · rw [h]
          have hne : y i ≠ 0 := by
            intro h'
            rw [hred, h'] at h
            exact absurd h (by decide)
          simp only [RH.LeechLattice.val_one2, Nat.cast_one]
          nlinarith [mul_self_pos.2 hne]
      have husum : ∑ i, (y i * y i - ((redN 32 y i).val : ℤ)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← wt_eq_sum_val, hwt]
        have : ∑ i, y i * y i = 8 := hy8
        rw [this]
        norm_num
      have hu : ∀ i, y i * y i = ((redN 32 y i).val : ℤ) := fun i => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hu0 j).1 husum i (Finset.mem_univ _)
        linarith
      let s : Fin 32 → ZMod 2 := fun i => if y i = -1 then 1 else 0
      have hyval : ∀ i, y i = ((redN 32 y i).val : ℤ) - 2 * ((s i).val : ℤ) := fun i => by
        have h := hu i
        rcases z2cases (redN 32 y i) with hw' | hw'
        · rw [hw'] at h ⊢
          simp only [RH.LeechLattice.val_zero2, Nat.cast_zero] at h
          have : y i = 0 := mul_self_eq_zero.1 h
          simp [s, this]
        · rw [hw'] at h ⊢
          simp only [RH.LeechLattice.val_one2, Nat.cast_one] at h
          rcases mul_self_eq_one_iff.1 h with h1 | h1 <;> simp [s, h1]
      have hsw : ∀ i, redN 32 y i = 0 → s i = 0 := fun i h => by
        have := hyval i
        rw [h] at this
        simp only [RH.LeechLattice.val_zero2, Nat.cast_zero, zero_sub] at this
        rcases z2cases (s i) with hs | hs
        · exact hs
        · rw [hs] at this
          simp only [RH.LeechLattice.val_one2, Nat.cast_one, mul_one] at this
          simp [s, this]
      have hsev : Even (wt s) := by
        have hsum : ∑ i, y i = 8 - 2 * (wt s : ℤ) := by
          rw [Finset.sum_congr rfl fun i _ => hyval i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
            ← Nat.cast_sum, ← wt_eq_sum_val, ← wt_eq_sum_val, hwt]
          norm_num
        rw [hsum] at hy4
        rw [Nat.even_iff]
        omega
      refine ⟨⟨(v, s), by rw [hv']; exact hwt, fun i h => hsw i (by rw [← hv']; exact h), hsev⟩, ?_⟩
      funext i
      simp only [octVec, hv', dblV]
      rw [hyval i]
      rcases z2cases (redN 32 y i) with hw' | hw'
      · simp [hw', hsw i hw']
      · rcases z2cases (s i) with hs | hs <;> simp [hw', hs]
  · left
    have hsq : ∀ i, (1 + 2 * y i) * (1 + 2 * y i) = 1 := by
      have hnn : ∀ i, 0 ≤ (1 + 2 * y i) * (1 + 2 * y i) - 1 := fun i => by
        rcases le_or_gt 0 (y i) with h | h <;> nlinarith
      have hs : ∑ i, ((1 + 2 * y i) * (1 + 2 * y i) - 1) = 0 := by
        rw [Finset.sum_sub_distrib]
        have : ∑ i, (1 + 2 * y i) * (1 + 2 * y i) = 32 := h32
        rw [this]
        simp
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 hs i (Finset.mem_univ _)
      linarith
    have hy01 : ∀ i, y i = 0 ∨ y i = -1 := fun i => by
      rcases mul_self_eq_one_iff.1 (hsq i) with h | h <;> omega
    obtain ⟨v, hv⟩ := (hD.mem y).1 hyA
    have hv' : v ᵥ* G = redN 32 y := hv
    refine ⟨v, funext fun i => ?_⟩
    simp only [oneVec, glV, hv', redN_apply]
    rcases hy01 i with h | h <;> rw [h] <;> decide

theorem oneVec_injective (R : Matrix (Fin 32) (Fin 16) (ZMod 2)) (hR : G * R = 1) : Function.Injective (oneVec G) := by
  intro v v' h
  have hw : v ᵥ* G = v' ᵥ* G := funext fun i => by
    have := congrFun h i
    simp only [oneVec] at this
    rcases z2cases ((v ᵥ* G) i) with a | a <;> rcases z2cases ((v' ᵥ* G) i) with b | b
    · rw [a, b]
    · rw [a, b] at this
      simp at this
    · rw [a, b] at this
      simp at this
    · rw [a, b]
  exact vecMul_injective G R hR hw

theorem fourVec_support (p : {q : Fin 32 × Fin 32 × Bool × Bool // q.1 < q.2.1}) (l : Fin 32) :
    fourVec p l ≠ 0 ↔ l = p.1.1 ∨ l = p.1.2.1 := by
  obtain ⟨⟨i, j, a, b⟩, hij⟩ := p
  have hne : i ≠ j := ne_of_lt hij
  simp only [fourVec, Pi.add_apply]
  by_cases hli : l = i
  · subst hli
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne]
    cases a <;> simp
  · by_cases hlj : l = j
    · subst hlj
      rw [Pi.single_eq_of_ne hli, Pi.single_eq_same]
      cases b <;> simp [hli]
    · rw [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
      simp [hli, hlj]

theorem fourVec_injective : Function.Injective fourVec := by
  rintro ⟨⟨i, j, a, b⟩, hij⟩ ⟨⟨i', j', a', b'⟩, hij'⟩ h
  have hs : ∀ l, (l = i ∨ l = j) ↔ (l = i' ∨ l = j') := fun l => by
    rw [← fourVec_support ⟨(i, j, a, b), hij⟩ l, ← fourVec_support ⟨(i', j', a', b'), hij'⟩ l, h]
  have hi := (hs i).1 (Or.inl rfl)
  have hj := (hs j).1 (Or.inr rfl)
  have hi' := (hs i').2 (Or.inl rfl)
  have hij0 : i < j := hij
  have hij0' : i' < j' := hij'
  have hii : i = i' := by
    rcases hi with h1 | h1
    · exact h1
    · rcases hi' with h2 | h2
      · exact h2.symm
      · exfalso
        have hlt : i < i :=
          calc i < j := hij0
            _ = i' := h2.symm
            _ < j' := hij0'
            _ = i := h1.symm
        exact lt_irrefl _ hlt
  have hjj : j = j' := by
    rcases hj with h3 | h3
    · exfalso
      have hlt : i < i := by
        calc i < j := hij0
          _ = i' := h3
          _ = i := hii.symm
      exact lt_irrefl _ hlt
    · exact h3
  subst hii hjj
  have hne : i ≠ j := ne_of_lt hij
  have hvi := congrFun h i
  have hvj := congrFun h j
  simp only [fourVec, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    add_zero, zero_add] at hvi hvj
  have haa : a = a' := by cases a <;> cases a' <;> simp_all
  have hbb : b = b' := by cases b <;> cases b' <;> simp_all
  subst haa hbb
  rfl

theorem octVec_injective (R : Matrix (Fin 32) (Fin 16) (ZMod 2)) (hR : G * R = 1) : Function.Injective (octVec G) := by
  rintro ⟨⟨v, s⟩, h1⟩ ⟨⟨v', s'⟩, h2⟩ h
  have hval : ∀ l, octVec G ⟨(v, s), h1⟩ l = octVec G ⟨(v', s'), h2⟩ l := fun l => congrFun h l
  have hw : v ᵥ* G = v' ᵥ* G := funext fun l => by
    have := hval l
    simp only [octVec] at this
    rcases z2cases ((v ᵥ* G) l) with a | a <;> rcases z2cases ((v' ᵥ* G) l) with b | b
    · rw [a, b]
    · rw [a, b] at this
      simp only [if_true, one_ne_zero, if_false] at this
      split_ifs at this <;> norm_num at this
    · rw [a, b] at this
      simp only [if_true, one_ne_zero, if_false] at this
      split_ifs at this <;> norm_num at this
    · rw [a, b]
  have hvv : v = v' := vecMul_injective G R hR hw
  subst hvv
  have hss : s = s' := funext fun l => by
    rcases z2cases ((v ᵥ* G) l) with a | a
    · exact (h1.2.1 l a).trans (h2.2.1 l a).symm
    · have := hval l
      simp only [octVec, a, one_ne_zero, if_false] at this
      rcases z2cases (s l) with c | c <;> rcases z2cases (s' l) with d | d <;> simp_all
  subst hss
  rfl

set_option linter.constructorNameAsVariable false in
/-- For a word `w` of weight 8, the sign words `s ≤ w` of even weight number `2⁷ = 128`. -/
theorem card_signs (w : Fin 32 → ZMod 2) (hw : wt w = 8) :
    (Finset.univ.filter fun s : Fin 32 → ZMod 2 => (∀ i, w i = 0 → s i = 0) ∧ Even (wt s)).card = 128 := by
  rw [← RH.LeechLattice.card_even_subsets (RH.CodeDescent.supp w) hw]
  refine Finset.card_nbij' (fun s => RH.CodeDescent.supp s) (fun T i => if i ∈ T then 1 else 0) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
    refine ⟨fun i hi => ?_, hs.2⟩
    simp only [RH.CodeDescent.supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h0 => hi (hs.1 i h0)
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hT
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have hsupp : RH.CodeDescent.supp (fun i => if i ∈ T then (1 : ZMod 2) else 0) = T := by
      ext i
      by_cases h : i ∈ T <;> simp [RH.CodeDescent.supp, h]
    refine ⟨fun i h0 => ?_, ?_⟩
    · have hiT : i ∉ T := fun hi => by
        have := hT.1 hi
        simp [RH.CodeDescent.supp, h0] at this
      simp [hiT]
    · rw [RH.CodeDescent.wt_eq_card_supp, hsupp]
      exact hT.2
  · intro s _
    funext i
    rcases z2cases (s i) with h | h <;> simp [RH.CodeDescent.supp, h]
  · intro T _
    ext i
    by_cases h : i ∈ T <;> simp [RH.CodeDescent.supp, h]

theorem card_oneDom : Fintype.card (Fin 16 → ZMod 2) = 65536 := by
  simp [ZMod.card]

theorem card_fourDom : Fintype.card {q : Fin 32 × Fin 32 × Bool × Bool // q.1 < q.2.1} = 1984 := by
  rw [Fintype.card_subtype]
  decide +kernel

theorem card_OctSign (h620 : (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* G) = 8).card = 620) :
    Fintype.card (OctSign G) = 79360 := by
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have inner : ∀ v : Fin 16 → ZMod 2,
      (∑ s : Fin 32 → ZMod 2, if wt (v ᵥ* G) = 8 ∧ (∀ i, (v ᵥ* G) i = 0 → s i = 0) ∧
        Even (wt s) then 1 else 0) = if wt (v ᵥ* G) = 8 then 128 else 0 := fun v => by
    by_cases h : wt (v ᵥ* G) = 8
    · simp only [h, true_and, if_true]
      rw [← Finset.card_filter]
      exact card_signs _ h
    · simp only [h, false_and, if_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun v _ => inner v, ← Finset.sum_filter, Finset.sum_const, h620, smul_eq_mul]

theorem oneVec_zero_odd (v : Fin 16 → ZMod 2) : ¬ (2 : ℤ) ∣ oneVec G v 0 := by
  simp only [oneVec]
  split_ifs <;> decide

theorem fourVec_zero_even (p : {q : Fin 32 × Fin 32 × Bool × Bool // q.1 < q.2.1}) : (2 : ℤ) ∣ fourVec p 0 := by
  simp only [fourVec, Pi.add_apply, Pi.single_apply]
  split_ifs <;> decide

theorem octVec_zero_even (p : OctSign G) : (2 : ℤ) ∣ octVec G p 0 := by
  simp only [octVec]
  split_ifs <;> decide

theorem octVec_ne_four (p : OctSign G) (l : Fin 32) : octVec G p l ≠ 4 ∧ octVec G p l ≠ -4 := by
  simp only [octVec]
  split_ifs <;> decide

theorem fourVec_at (p : {q : Fin 32 × Fin 32 × Bool × Bool // q.1 < q.2.1}) :
    fourVec p p.1.1 = 4 ∨ fourVec p p.1.1 = -4 := by
  obtain ⟨⟨i, j, a, b⟩, hij⟩ := p
  simp only [fourVec, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hij), add_zero]
  cases a <;> simp

/-- **The glued lattice has 146880 vectors of norm 4**: `65536` of shape `(±1³²)` (one per codeword), `1984` of shape
`(±4², 0³⁰)`, `79360 = 620 · 128` of shape `(±2⁸, 0²⁴)` (a weight-8 word and an even set of minus signs). -/
theorem shell_ncard (hD : CodeData G A) (R : Matrix (Fin 32) (Fin 16) (ZMod 2)) (hR : G * R = 1)
    (h620 : (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* G) = 8).card = 620) :
    {z : Fin 32 → ℤ | z ∈ glueL A h1 ∧ z ⬝ᵥ z = 32}.ncard = 146880 := by
  have heq : {z : Fin 32 → ℤ | z ∈ glueL A h1 ∧ z ⬝ᵥ z = 32} =
      Set.range (oneVec G) ∪ Set.range fourVec ∪ Set.range (octVec G) := by
    ext z
    constructor
    · rintro ⟨hz, h32⟩
      rcases shell_cases hD hz h32 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩)
      exacts [oneVec_mem hD p, fourVec_mem hD p, octVec_mem hD p]
  have d1 : Disjoint (Set.range (oneVec G)) (Set.range fourVec) := by
    rw [Set.disjoint_left]
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    exact oneVec_zero_odd p (hq ▸ fourVec_zero_even q)
  have d2 : Disjoint (Set.range (oneVec G) ∪ Set.range fourVec) (Set.range (octVec G)) := by
    rw [Set.disjoint_left]
    rintro x (⟨p, rfl⟩ | ⟨p, rfl⟩) ⟨q, hq⟩
    · exact oneVec_zero_odd p (hq ▸ octVec_zero_even q)
    · have h4 := fourVec_at p
      have h5 := octVec_ne_four q p.1.1
      rw [hq] at h5
      rcases h4 with h | h
      · exact h5.1 h
      · exact h5.2 h
  rw [heq, Set.ncard_union_eq d2, Set.ncard_union_eq d1, Set.ncard_range_of_injective (oneVec_injective R hR),
    Set.ncard_range_of_injective fourVec_injective, Set.ncard_range_of_injective (octVec_injective R hR),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_oneDom, card_fourDom,
    card_OctSign h620]

end Shells

/-! ## 3. The two rank-32 rungs -/

theorem rm_codeData : CodeData (Gm rmMasksF) (constrA rmGenF) where
  mem y := by
    show redN 32 y ∈ rowCode rmGenF ↔ _
    rw [rmGenF_eq_mask_mat]
    rfl
  sde := rm_selfDualEven
  min8 y hy h0 := by
    rw [← RH.CodeDescent.constrA_monGen_two_five] at hy
    exact le_trans (by norm_num) (RH.CodeDescent.rm_minWeight 2 5 _ hy h0)

/-- The rows of the mask basis `qrBasisF` are rows 0–14 and 31 of `qrGenF`. -/
def qrSel : Matrix (Fin 16) (Fin 32) (ZMod 2) :=
  Matrix.of fun j r => if (r : ℕ) = (if (j : ℕ) < 15 then (j : ℕ) else 31) then 1 else 0

theorem qr_sel : qrSel * qrGenF = Gm qrBasisF := by decide +kernel

theorem rowCode_qr_eq : rowCode qrGenF = rowCode (Gm qrBasisF) := by
  apply le_antisymm
  · rw [← qrGen_eq, qrGen_eq_V]
    exact RH.PrimeLadder.rowCode_mul_le _ _
  · rw [← qr_sel]
    exact RH.PrimeLadder.rowCode_mul_le _ _

theorem qr_codeData : CodeData (Gm qrBasisF) (constrA qrGenF) where
  mem y := by
    show redN 32 y ∈ rowCode qrGenF ↔ _
    rw [rowCode_qr_eq]
  sde := qr_selfDualEven
  min8 y hy h0 := by
    rw [← RH.PrimeLadder.constrA_qr31] at hy
    exact RH.PrimeLadder.qr31_minWeight _ hy h0

/-- **`RM(2, 5)` glued: 146880 vectors of norm 4.** -/
theorem rm_shell_ncard : {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard = 146880 :=
  shell_ncard rm_codeData rmR rm_R rm_w8

/-- **`QR(31)` glued: 146880 vectors of norm 4.** -/
theorem qr_shell_ncard : {z : Fin 32 → ℤ | z ∈ L32qr ∧ z ⬝ᵥ z = 32}.ncard = 146880 :=
  shell_ncard qr_codeData qrR qr_R qr_w8

open RH.LeechLock (ThetaBW) in
/-- **The theta coefficients to `q²`**: each glued lattice has no vector of norm 2 and 146880 of norm 4, the `q¹` and
`q²` coefficients of `Θ_BW = E₁₆ − (16320/3617)E₄Δ`. -/
theorem rm_theta_two :
    (({z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 16}.ncard : ℕ) : ℂ) = (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 1 ∧
      (({z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard : ℕ) : ℂ) = (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 2 := by
  rw [rootless32_rm.2.2, rm_shell_ncard, RH.LeechLock.bw_coeff_one, thetaBW_coeff_two]
  norm_num

open RH.LeechLock (ThetaBW) in
theorem qr_theta_two :
    (({z : Fin 32 → ℤ | z ∈ L32qr ∧ z ⬝ᵥ z = 16}.ncard : ℕ) : ℂ) = (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 1 ∧
      (({z : Fin 32 → ℤ | z ∈ L32qr ∧ z ⬝ᵥ z = 32}.ncard : ℕ) : ℂ) = (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 2 := by
  rw [rootless32_qr.2.2, qr_shell_ncard, RH.LeechLock.bw_coeff_one, thetaBW_coeff_two]
  norm_num

end RH.RootlessCount
