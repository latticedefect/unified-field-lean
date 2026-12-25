import Vendor.Whole.Dec25.TwoClassGenus.TwoClassGenus
import Vendor.Whole.Dec25.CongruentNumbers.TunnellOrders
import Vendor.Whole.Dec25.GaussianFrobenius.GaussianFrobenius

/-!
# Tunnell's genus at `p = 3`: the neighbour classes, so the class difference is a Hecke eigenvector at `3` with nothing assumed

* `nbrCount_eq_card` (every `p`): the count `nbrCount p a b c v n` of `RH.CongruentNumber` is one lattice count, the vectors `x` of norm
  `p² n` with `x ≡ t v (t ≠ 0)` or `x ≡ 0` and `B(v, x) ≡ 0 mod p²`: the vectors of `p L_v`.
* `count_of_cert`: an integer matrix `M` with `Q(M w) = 9 Q'(w)`, `M N = N M = 9`, `M` carrying `ℤ³` into `3 L_v` and `N` carrying
  `3 L_v` into `9 ℤ³` (two congruence checks over `(ℤ/9)³`, by `decide`) makes the neighbour count of `v` the count of `Q'`.
* `tunnellNeighbours_three`: at `p = 3` the four `3`-neighbours of `Λ₀ = x² + 2y² + 8z²` are `Λ₀`; of `Λ = x² + 2y² + 32z²` the lines
  `[1:1:0]`, `[1:2:0]` give `Λ` and `[1:0:1]`, `[1:0:2]` give `Λ'` (certificates computed by search, each checked here).
* **`tunnell_eigen_three`**: with nothing assumed, `C(9n) + χ(−n) C(n) + 3 C(n/9) = 0` for every odd `n`, `C = R(2, 32) − R'(2) = 2a`:
  the class difference is an eigenvector of `T(9)` with eigenvalue `0 = a₃` of `y² = x³ − x` (`GenusHeckeEigen` at `p = 3`).
-/

set_option autoImplicit false

-- an import makes the classical instances global; the checks below need the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TwoClassGenus

open Finset RH.CongruentNumber

/-! ## 1. The neighbour count as one lattice count -/

section Merge

variable {p : ℕ} [hpr : Fact p.Prime] {a b c : ℕ}

/-- `Q(x) = a x₁² + b x₂² + c x₃²`. -/
def Qf (a b c : ℕ) (x : ℤ × ℤ × ℤ) : ℤ := (a : ℤ) * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2

/-- `B(v̂, x)` for the lift `v̂` of `v` by `ZMod.val`. -/
def Sv (a b c : ℕ) (v : ZMod p × ZMod p × ZMod p) (x : ℤ × ℤ × ℤ) : ℤ :=
  (a : ℤ) * (v.1.val : ℤ) * x.1 + b * (v.2.1.val : ℤ) * x.2.1 + c * (v.2.2.val : ℤ) * x.2.2

/-- The defining condition of `p L_v` on the vectors of norm `≡ 0 mod p²`. -/
def InL (p : ℕ) [Fact p.Prime] (a b c : ℕ) (v : ZMod p × ZMod p × ZMod p) (x : ℤ × ℤ × ℤ) : Prop :=
  (redp p x ≠ 0 ∧ ∃ t : ZMod p, t ≠ 0 ∧ redp p x = t • v) ∨ (redp p x = 0 ∧ ((Sv a b c v x : ℤ) : ZMod (p ^ 2)) = 0)

instance instDecInL (p : ℕ) [Fact p.Prime] (a b c : ℕ) (v : ZMod p × ZMod p × ZMod p) : DecidablePred (InL p a b c v) :=
  fun x => by unfold InL; infer_instance

/-- The vectors of norm `p² n` of `p L_v`. -/
def nbrSet (p : ℕ) [Fact p.Prime] (a b c : ℕ) (v : ZMod p × ZMod p × ZMod p) (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (tripleBox (p ^ 2 * n)).filter fun x => Qf a b c x = ((p ^ 2 * n : ℕ) : ℤ) ∧ InL p a b c v x

theorem Sv_cast (v : ZMod p × ZMod p × ZMod p) (x : ℤ × ℤ × ℤ) : ((Sv a b c v x : ℤ) : ZMod p) = bbar p a b c v (redp p x) := by
  unfold Sv bbar redp
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]
  ring

def smulp (p : ℕ) (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := ((p : ℤ) * x.1, (p : ℤ) * x.2.1, (p : ℤ) * x.2.2)
def divp (p : ℕ) (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1 / p, x.2.1 / p, x.2.2 / p)

theorem Qf_smulp (x : ℤ × ℤ × ℤ) : Qf a b c (smulp p x) = (p : ℤ) ^ 2 * Qf a b c x := by unfold Qf smulp; ring
theorem Sv_smulp (v : ZMod p × ZMod p × ZMod p) (x : ℤ × ℤ × ℤ) : Sv a b c v (smulp p x) = (p : ℤ) * Sv a b c v x := by
  unfold Sv smulp; ring

theorem redp_eq_zero_iff (x : ℤ × ℤ × ℤ) : redp p x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2.1 ∧ (p : ℤ) ∣ x.2.2 := by
  unfold redp
  simp only [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem smulp_divp {x : ℤ × ℤ × ℤ} (h : redp p x = 0) : smulp p (divp p x) = x := by
  obtain ⟨h1, h2, h3⟩ := (redp_eq_zero_iff x).1 h
  unfold smulp divp
  rw [Int.mul_ediv_cancel' h1, Int.mul_ediv_cancel' h2, Int.mul_ediv_cancel' h3]

theorem divp_smulp (x : ℤ × ℤ × ℤ) : divp p (smulp p x) = x := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast hpr.out.ne_zero
  unfold smulp divp
  rw [Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp]

theorem redp_smulp (x : ℤ × ℤ × ℤ) : redp p (smulp p x) = 0 := by
  rw [redp_eq_zero_iff]; unfold smulp; exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩

theorem sq_cast_zero_iff (s : ℤ) : (((p : ℤ) * s : ℤ) : ZMod (p ^ 2)) = 0 ↔ ((s : ℤ) : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast hpr.out.ne_zero
  push_cast
  rw [sq]
  exact mul_dvd_mul_iff_left hp

/-- **The neighbour count is one lattice count.** -/
theorem nbrCount_eq_card (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (v : ZMod p × ZMod p × ZMod p) (n : ℕ) :
    nbrCount p a b c v n = (nbrSet p a b c v n).card := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpr.out.ne_zero
  unfold nbrSet InL
  simp only [and_or_left]
  rw [filter_or, card_union_of_disjoint]
  · unfold nbrCount
    congr 1
    refine card_nbij' (smulp p) (divp p) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => divp_smulp x)
      (fun x hx => smulp_divp (mem_filter.1 hx).2.2.1)
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_coe] at hx ⊢
      obtain ⟨-, hq, hb'⟩ := hx
      have hq' : Qf a b c (smulp p x) = ((p ^ 2 * n : ℕ) : ℤ) := by rw [Qf_smulp]; unfold Qf; rw [hq]; push_cast; ring
      refine ⟨mem_tripleBox_diag ha hb hc hq', hq', redp_smulp x, ?_⟩
      rw [Sv_smulp, sq_cast_zero_iff, Sv_cast, hb']
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_coe] at hx ⊢
      obtain ⟨-, hq, h0, hs⟩ := hx
      have e := smulp_divp h0
      have hq' : Qf a b c (divp p x) = n := by
        rw [← e, Qf_smulp] at hq
        have : (p : ℤ) ^ 2 * Qf a b c (divp p x) = (p : ℤ) ^ 2 * n := by rw [hq]; push_cast; ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this
      refine ⟨mem_tripleBox_diag ha hb hc hq', hq', ?_⟩
      rw [← e, Sv_smulp, sq_cast_zero_iff, Sv_cast] at hs
      exact hs
  · refine disjoint_filter.2 fun x _ h1 h2 => h1.2.1 h2.2.1

end Merge

/-! ## 2. Certificates at `p = 3` -/

section Three

instance fact_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- A `3 × 3` integer matrix acting on `ℤ³`. -/
def lin (M : Matrix (Fin 3) (Fin 3) ℤ) (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (M 0 0 * x.1 + M 0 1 * x.2.1 + M 0 2 * x.2.2, M 1 0 * x.1 + M 1 1 * x.2.1 + M 1 2 * x.2.2,
    M 2 0 * x.1 + M 2 1 * x.2.1 + M 2 2 * x.2.2)

/-- The same on `(ℤ/9)³`. -/
def lin9 (M : Matrix (Fin 3) (Fin 3) ℤ) (x : ZMod (3 ^ 2) × ZMod (3 ^ 2) × ZMod (3 ^ 2)) :
    ZMod (3 ^ 2) × ZMod (3 ^ 2) × ZMod (3 ^ 2) :=
  ((M 0 0 : ZMod (3 ^ 2)) * x.1 + (M 0 1 : ZMod (3 ^ 2)) * x.2.1 + (M 0 2 : ZMod (3 ^ 2)) * x.2.2,
    (M 1 0 : ZMod (3 ^ 2)) * x.1 + (M 1 1 : ZMod (3 ^ 2)) * x.2.1 + (M 1 2 : ZMod (3 ^ 2)) * x.2.2,
    (M 2 0 : ZMod (3 ^ 2)) * x.1 + (M 2 1 : ZMod (3 ^ 2)) * x.2.1 + (M 2 2 : ZMod (3 ^ 2)) * x.2.2)

/-- Reduction mod `9`. -/
def r9 (x : ℤ × ℤ × ℤ) : ZMod (3 ^ 2) × ZMod (3 ^ 2) × ZMod (3 ^ 2) := ((x.1 : ZMod (3 ^ 2)), (x.2.1 : ZMod (3 ^ 2)), (x.2.2 : ZMod (3 ^ 2)))

theorem r9_lin (M : Matrix (Fin 3) (Fin 3) ℤ) (x : ℤ × ℤ × ℤ) : r9 (lin M x) = lin9 M (r9 x) := by
  unfold r9 lin lin9; push_cast; rfl

/-- Mod `9` to mod `3`. -/
def c3 (r : ZMod (3 ^ 2) × ZMod (3 ^ 2) × ZMod (3 ^ 2)) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (ZMod.castHom (by norm_num : 3 ∣ 3 ^ 2) (ZMod 3) r.1, ZMod.castHom (by norm_num : 3 ∣ 3 ^ 2) (ZMod 3) r.2.1,
    ZMod.castHom (by norm_num : 3 ∣ 3 ^ 2) (ZMod 3) r.2.2)

theorem c3_r9 (x : ℤ × ℤ × ℤ) : c3 (r9 x) = redp 3 x := by
  unfold c3 r9 redp; simp only [map_intCast]

/-- `B(v̂, ·)` mod `9`. -/
def Sv9 (a b c : ℕ) (v : ZMod 3 × ZMod 3 × ZMod 3) (r : ZMod (3 ^ 2) × ZMod (3 ^ 2) × ZMod (3 ^ 2)) : ZMod (3 ^ 2) :=
  (a : ZMod (3 ^ 2)) * (v.1.val : ZMod (3 ^ 2)) * r.1 + (b : ZMod (3 ^ 2)) * (v.2.1.val : ZMod (3 ^ 2)) * r.2.1 +
    (c : ZMod (3 ^ 2)) * (v.2.2.val : ZMod (3 ^ 2)) * r.2.2

/-- `Q` mod `9`. -/
def Q9 (a b c : ℕ) (r : ZMod (3 ^ 2) × ZMod (3 ^ 2) × ZMod (3 ^ 2)) : ZMod (3 ^ 2) :=
  (a : ZMod (3 ^ 2)) * r.1 ^ 2 + (b : ZMod (3 ^ 2)) * r.2.1 ^ 2 + (c : ZMod (3 ^ 2)) * r.2.2 ^ 2

/-- The condition `InL` mod `9`. -/
def InL9 (a b c : ℕ) (v : ZMod 3 × ZMod 3 × ZMod 3) (r : ZMod (3 ^ 2) × ZMod (3 ^ 2) × ZMod (3 ^ 2)) : Prop :=
  (c3 r ≠ 0 ∧ ∃ t : ZMod 3, t ≠ 0 ∧ c3 r = t • v) ∨ (c3 r = 0 ∧ Sv9 a b c v r = 0)

instance (a b c : ℕ) (v) (r) : Decidable (InL9 a b c v r) := by unfold InL9; infer_instance

theorem inL_iff (a b c : ℕ) (v : ZMod 3 × ZMod 3 × ZMod 3) (x : ℤ × ℤ × ℤ) : InL 3 a b c v x ↔ InL9 a b c v (r9 x) := by
  have e : ((Sv a b c v x : ℤ) : ZMod (3 ^ 2)) = Sv9 a b c v (r9 x) := by unfold Sv Sv9 r9; push_cast; ring
  unfold InL InL9
  rw [c3_r9, e]

theorem Q9_r9 (a b c : ℕ) (x : ℤ × ℤ × ℤ) : ((Qf a b c x : ℤ) : ZMod (3 ^ 2)) = Q9 a b c (r9 x) := by
  unfold Qf Q9 r9; push_cast; ring

/-- **A certificate makes the neighbour count of `v` the count of `Q'`.** -/
theorem count_of_cert {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (v : ZMod 3 × ZMod 3 × ZMod 3)
    (Qt : ℤ × ℤ × ℤ → ℤ) (hbox : ∀ (w : ℤ × ℤ × ℤ) (m : ℕ), Qt w = m → w ∈ tripleBox m) (M N : Matrix (Fin 3) (Fin 3) ℤ)
    (hQ : ∀ w, Qf a b c (lin M w) = 9 * Qt w) (hNM : ∀ w, lin N (lin M w) = ((9 : ℤ) * w.1, (9 : ℤ) * w.2.1, (9 : ℤ) * w.2.2))
    (hMN : ∀ x, lin M (lin N x) = ((9 : ℤ) * x.1, (9 : ℤ) * x.2.1, (9 : ℤ) * x.2.2))
    (hmem : ∀ r, InL9 a b c v (lin9 M r)) (hint : ∀ r, InL9 a b c v r → Q9 a b c r = 0 → lin9 N r = 0) (n : ℕ) :
    (nbrSet 3 a b c v n).card = ((tripleBox n).filter fun w => Qt w = n).card := by
  symm
  have div9 : ∀ x, InL9 a b c v (r9 x) → Q9 a b c (r9 x) = 0 →
      lin M (divp 9 (lin N x)) = x ∧ lin N x = smulp 9 (divp 9 (lin N x)) := fun x h1 h2 => by
    have h0 := hint (r9 x) h1 h2
    rw [← r9_lin] at h0
    have hd : (9 : ℤ) ∣ (lin N x).1 ∧ (9 : ℤ) ∣ (lin N x).2.1 ∧ (9 : ℤ) ∣ (lin N x).2.2 := by
      unfold r9 at h0
      simp only [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact_mod_cast h0
    have e : lin N x = smulp 9 (divp 9 (lin N x)) := by
      simp only [smulp, divp, Nat.cast_ofNat]
      rw [Int.mul_ediv_cancel' hd.1, Int.mul_ediv_cancel' hd.2.1, Int.mul_ediv_cancel' hd.2.2]
    refine ⟨?_, e⟩
    have h3 := hMN x
    rw [e] at h3
    have h4 : ∀ y, lin M (smulp 9 y) = smulp 9 (lin M y) := fun y => by
      simp only [lin, smulp, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
    rw [h4] at h3
    simp only [smulp, Nat.cast_ofNat] at h3
    simp only [Prod.mk.injEq] at h3
    obtain ⟨e1, e2, e3⟩ := h3
    ext
    · exact mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by exact_mod_cast e1)
    · exact mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by exact_mod_cast e2)
    · exact mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by exact_mod_cast e3)
  refine card_nbij' (lin M) (fun x => divp 9 (lin N x)) (fun w hw => ?_) (fun x hx => ?_) (fun w _ => ?_) (fun x hx => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, nbrSet] at hw ⊢
    have hq : Qf a b c (lin M w) = ((3 ^ 2 * n : ℕ) : ℤ) := by rw [hQ, hw.2]; push_cast; ring
    refine ⟨mem_tripleBox_diag ha hb hc hq, hq, ?_⟩
    rw [inL_iff, r9_lin]
    exact hmem _
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, nbrSet] at hx ⊢
    obtain ⟨-, hq, hl⟩ := hx
    have hq9 : Q9 a b c (r9 x) = 0 := by
      rw [← Q9_r9, hq, ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact Dvd.intro _ rfl
    obtain ⟨e1, -⟩ := div9 x ((inL_iff a b c v x).1 hl) hq9
    have hqt : Qt (divp 9 (lin N x)) = n := by
      have h := hQ (divp 9 (lin N x))
      rw [e1, hq] at h
      push_cast at h
      linarith
    exact ⟨hbox _ _ hqt, hqt⟩
  · show divp 9 (lin N (lin M w)) = w
    rw [hNM w]
    simp only [divp, Nat.cast_ofNat]
    rw [Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, nbrSet] at hx
    obtain ⟨-, hq, hl⟩ := hx
    have hq9 : Q9 a b c (r9 x) = 0 := by
      rw [← Q9_r9, hq, ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact Dvd.intro _ rfl
    exact (div9 x ((inL_iff a b c v x).1 hl) hq9).1

/-! ### The certificates -/

theorem mem_L0_101 : ∀ r, InL9 1 2 8 ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) (lin9 !![-1, 0, -8; 0, -3, 0; -1, 0, 1] r) := by decide +kernel
theorem int_L0_101 : ∀ r, InL9 1 2 8 ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) r → Q9 1 2 8 r = 0 → lin9 !![-1, 0, -8; 0, -3, 0; -1, 0, 1] r = 0 := by decide +kernel
theorem cnt_L0_101 (n : ℕ) : nbrCount 3 1 2 8 ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, 0, -8; 0, -3, 0; -1, 0, 1] !![-1, 0, -8; 0, -3, 0; -1, 0, 1]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L0_101 int_L0_101 n

theorem mem_L0_102 : ∀ r, InL9 1 2 8 ((1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) (lin9 !![-1, 0, -8; 0, -3, 0; 1, 0, -1] r) := by decide +kernel
theorem int_L0_102 : ∀ r, InL9 1 2 8 ((1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) r → Q9 1 2 8 r = 0 → lin9 !![-1, 0, 8; 0, -3, 0; -1, 0, -1] r = 0 := by decide +kernel
theorem cnt_L0_102 (n : ℕ) : nbrCount 3 1 2 8 ((1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, 0, -8; 0, -3, 0; 1, 0, -1] !![-1, 0, 8; 0, -3, 0; -1, 0, -1]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L0_102 int_L0_102 n

theorem mem_L0_110 : ∀ r, InL9 1 2 8 ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) (lin9 !![-1, -4, 0; 2, -1, 0; 0, 0, -3] r) := by decide +kernel
theorem int_L0_110 : ∀ r, InL9 1 2 8 ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) r → Q9 1 2 8 r = 0 → lin9 !![-1, 4, 0; -2, -1, 0; 0, 0, -3] r = 0 := by decide +kernel
theorem cnt_L0_110 (n : ℕ) : nbrCount 3 1 2 8 ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, -4, 0; 2, -1, 0; 0, 0, -3] !![-1, 4, 0; -2, -1, 0; 0, 0, -3]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L0_110 int_L0_110 n

theorem mem_L0_120 : ∀ r, InL9 1 2 8 ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) (lin9 !![-1, -4, 0; -2, 1, 0; 0, 0, -3] r) := by decide +kernel
theorem int_L0_120 : ∀ r, InL9 1 2 8 ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) r → Q9 1 2 8 r = 0 → lin9 !![-1, -4, 0; -2, 1, 0; 0, 0, -3] r = 0 := by decide +kernel
theorem cnt_L0_120 (n : ℕ) : nbrCount 3 1 2 8 ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, -4, 0; -2, 1, 0; 0, 0, -3] !![-1, -4, 0; -2, 1, 0; 0, 0, -3]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L0_120 int_L0_120 n

theorem mem_L0_201 : ∀ r, InL9 1 2 8 ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) (lin9 !![-1, 0, -8; 0, -3, 0; 1, 0, -1] r) := by decide +kernel
theorem int_L0_201 : ∀ r, InL9 1 2 8 ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) r → Q9 1 2 8 r = 0 → lin9 !![-1, 0, 8; 0, -3, 0; -1, 0, -1] r = 0 := by decide +kernel
theorem cnt_L0_201 (n : ℕ) : nbrCount 3 1 2 8 ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, 0, -8; 0, -3, 0; 1, 0, -1] !![-1, 0, 8; 0, -3, 0; -1, 0, -1]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L0_201 int_L0_201 n

theorem mem_L0_202 : ∀ r, InL9 1 2 8 ((2 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) (lin9 !![-1, 0, -8; 0, -3, 0; -1, 0, 1] r) := by decide +kernel
theorem int_L0_202 : ∀ r, InL9 1 2 8 ((2 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) r → Q9 1 2 8 r = 0 → lin9 !![-1, 0, -8; 0, -3, 0; -1, 0, 1] r = 0 := by decide +kernel
theorem cnt_L0_202 (n : ℕ) : nbrCount 3 1 2 8 ((2 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, 0, -8; 0, -3, 0; -1, 0, 1] !![-1, 0, -8; 0, -3, 0; -1, 0, 1]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L0_202 int_L0_202 n

theorem mem_L0_210 : ∀ r, InL9 1 2 8 ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) (lin9 !![-1, -4, 0; -2, 1, 0; 0, 0, -3] r) := by decide +kernel
theorem int_L0_210 : ∀ r, InL9 1 2 8 ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) r → Q9 1 2 8 r = 0 → lin9 !![-1, -4, 0; -2, 1, 0; 0, 0, -3] r = 0 := by decide +kernel
theorem cnt_L0_210 (n : ℕ) : nbrCount 3 1 2 8 ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, -4, 0; -2, 1, 0; 0, 0, -3] !![-1, -4, 0; -2, 1, 0; 0, 0, -3]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L0_210 int_L0_210 n

theorem mem_L0_220 : ∀ r, InL9 1 2 8 ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) (lin9 !![-1, -4, 0; 2, -1, 0; 0, 0, -3] r) := by decide +kernel
theorem int_L0_220 : ∀ r, InL9 1 2 8 ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) r → Q9 1 2 8 r = 0 → lin9 !![-1, 4, 0; -2, -1, 0; 0, 0, -3] r = 0 := by decide +kernel
theorem cnt_L0_220 (n : ℕ) : nbrCount 3 1 2 8 ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, -4, 0; 2, -1, 0; 0, 0, -3] !![-1, 4, 0; -2, -1, 0; 0, 0, -3]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L0_220 int_L0_220 n

theorem mem_L_101 : ∀ r, InL9 1 2 32 ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) (lin9 !![0, -2, -7; -3, 0, 0; 0, 1, -1] r) := by decide +kernel
theorem int_L_101 : ∀ r, InL9 1 2 32 ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) r → Q9 1 2 32 r = 0 → lin9 !![0, -3, 0; -1, 0, 7; -1, 0, -2] r = 0 := by decide +kernel
theorem cnt_L_101 (n : ℕ) : nbrCount 3 1 2 32 ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h) !![0, -2, -7; -3, 0, 0; 0, 1, -1] !![0, -3, 0; -1, 0, 7; -1, 0, -2]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L_101 int_L_101 n

theorem mem_L_102 : ∀ r, InL9 1 2 32 ((1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) (lin9 !![0, -2, -7; -3, 0, 0; 0, -1, 1] r) := by decide +kernel
theorem int_L_102 : ∀ r, InL9 1 2 32 ((1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) r → Q9 1 2 32 r = 0 → lin9 !![0, -3, 0; -1, 0, -7; -1, 0, 2] r = 0 := by decide +kernel
theorem cnt_L_102 (n : ℕ) : nbrCount 3 1 2 32 ((1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h) !![0, -2, -7; -3, 0, 0; 0, -1, 1] !![0, -3, 0; -1, 0, -7; -1, 0, 2]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L_102 int_L_102 n

theorem mem_L_110 : ∀ r, InL9 1 2 32 ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) (lin9 !![-1, -4, 0; 2, -1, 0; 0, 0, -3] r) := by decide +kernel
theorem int_L_110 : ∀ r, InL9 1 2 32 ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) r → Q9 1 2 32 r = 0 → lin9 !![-1, 4, 0; -2, -1, 0; 0, 0, -3] r = 0 := by decide +kernel
theorem cnt_L_110 (n : ℕ) : nbrCount 3 1 2 32 ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, -4, 0; 2, -1, 0; 0, 0, -3] !![-1, 4, 0; -2, -1, 0; 0, 0, -3]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L_110 int_L_110 n

theorem mem_L_120 : ∀ r, InL9 1 2 32 ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) (lin9 !![-1, -4, 0; -2, 1, 0; 0, 0, -3] r) := by decide +kernel
theorem int_L_120 : ∀ r, InL9 1 2 32 ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) r → Q9 1 2 32 r = 0 → lin9 !![-1, -4, 0; -2, 1, 0; 0, 0, -3] r = 0 := by decide +kernel
theorem cnt_L_120 (n : ℕ) : nbrCount 3 1 2 32 ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, -4, 0; -2, 1, 0; 0, 0, -3] !![-1, -4, 0; -2, 1, 0; 0, 0, -3]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L_120 int_L_120 n

theorem mem_L_201 : ∀ r, InL9 1 2 32 ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) (lin9 !![0, -2, -7; -3, 0, 0; 0, -1, 1] r) := by decide +kernel
theorem int_L_201 : ∀ r, InL9 1 2 32 ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) r → Q9 1 2 32 r = 0 → lin9 !![0, -3, 0; -1, 0, -7; -1, 0, 2] r = 0 := by decide +kernel
theorem cnt_L_201 (n : ℕ) : nbrCount 3 1 2 32 ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h) !![0, -2, -7; -3, 0, 0; 0, -1, 1] !![0, -3, 0; -1, 0, -7; -1, 0, 2]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L_201 int_L_201 n

theorem mem_L_202 : ∀ r, InL9 1 2 32 ((2 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) (lin9 !![0, -2, -7; -3, 0, 0; 0, 1, -1] r) := by decide +kernel
theorem int_L_202 : ∀ r, InL9 1 2 32 ((2 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) r → Q9 1 2 32 r = 0 → lin9 !![0, -3, 0; -1, 0, 7; -1, 0, -2] r = 0 := by decide +kernel
theorem cnt_L_202 (n : ℕ) : nbrCount 3 1 2 32 ((2 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h) !![0, -2, -7; -3, 0, 0; 0, 1, -1] !![0, -3, 0; -1, 0, 7; -1, 0, -2]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L_202 int_L_202 n

theorem mem_L_210 : ∀ r, InL9 1 2 32 ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) (lin9 !![-1, -4, 0; -2, 1, 0; 0, 0, -3] r) := by decide +kernel
theorem int_L_210 : ∀ r, InL9 1 2 32 ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) r → Q9 1 2 32 r = 0 → lin9 !![-1, -4, 0; -2, 1, 0; 0, 0, -3] r = 0 := by decide +kernel
theorem cnt_L_210 (n : ℕ) : nbrCount 3 1 2 32 ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, -4, 0; -2, 1, 0; 0, 0, -3] !![-1, -4, 0; -2, 1, 0; 0, 0, -3]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L_210 int_L_210 n

theorem mem_L_220 : ∀ r, InL9 1 2 32 ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) (lin9 !![-1, -4, 0; 2, -1, 0; 0, 0, -3] r) := by decide +kernel
theorem int_L_220 : ∀ r, InL9 1 2 32 ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) r → Q9 1 2 32 r = 0 → lin9 !![-1, 4, 0; -2, -1, 0; 0, 0, -3] r = 0 := by decide +kernel
theorem cnt_L_220 (n : ℕ) : nbrCount 3 1 2 32 ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_cert (by norm_num) (by norm_num) (by norm_num) _ (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h) !![-1, -4, 0; 2, -1, 0; 0, 0, -3] !![-1, 4, 0; -2, -1, 0; 0, 0, -3]
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩)
    (fun x => by simp only [lin]; simp; refine ⟨by ring, by ring, by ring⟩) mem_L_220 int_L_220 n


/-! ### The neighbour classes at `3` -/

/-- The lines `[1:1:0]`, `[1:2:0]` of the conic: their neighbours are in the class of `Λ`. -/
def S3 : Finset (ZMod 3 × ZMod 3 × ZMod 3) := {((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)), ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)), ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)), ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3))}

theorem iso_mem_iff (a b c : ℕ) (v : ZMod 3 × ZMod 3 × ZMod 3) : v ∈ isoStar 3 a b c ↔ v ≠ 0 ∧ qbar 3 a b c v = 0 := by
  unfold isoStar; rw [mem_filter]; simp

theorem iso8 : ∀ v : ZMod 3 × ZMod 3 × ZMod 3, v ≠ 0 ∧ qbar 3 1 2 8 v = 0 → v = ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) ∨ v = ((1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) ∨ v = ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) ∨ v = ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) ∨ v = ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) ∨ v = ((2 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) ∨ v = ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) ∨ v = ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) := by decide
theorem iso32 : ∀ v : ZMod 3 × ZMod 3 × ZMod 3, v ≠ 0 ∧ qbar 3 1 2 32 v = 0 → v = ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) ∨ v = ((1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) ∨ v = ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) ∨ v = ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) ∨ v = ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) ∨ v = ((2 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)) ∨ v = ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) ∨ v = ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) := by decide

theorem mem_S3 (v : ZMod 3 × ZMod 3 × ZMod 3) : v ∈ S3 ↔ v = ((1 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) ∨ v = ((1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) ∨ v = ((2 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3)) ∨ v = ((2 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3)) := by
  unfold S3; simp

/-- **The neighbour classes of Tunnell's genus at `3`**, with nothing assumed. -/
theorem tunnellNeighbours_three : TunnellNeighbours 3 S3 := by
  refine ⟨fun v hv n _ => ?_, fun v hv => ?_, fun v hv n _ => ?_, fun v hv n _ => ?_⟩
  · rcases iso8 v ((iso_mem_iff 1 2 8 v).1 hv) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt_L0_101 n
    · exact cnt_L0_102 n
    · exact cnt_L0_110 n
    · exact cnt_L0_120 n
    · exact cnt_L0_201 n
    · exact cnt_L0_202 n
    · exact cnt_L0_210 n
    · exact cnt_L0_220 n
  · rcases (mem_S3 v).1 hv with rfl | rfl | rfl | rfl <;> exact (iso_mem_iff 1 2 32 _).2 (by decide)
  · rcases (mem_S3 v).1 hv with rfl | rfl | rfl | rfl
    · exact cnt_L_110 n
    · exact cnt_L_120 n
    · exact cnt_L_210 n
    · exact cnt_L_220 n
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    rcases iso32 v ((iso_mem_iff 1 2 32 v).1 h1) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt_L_101 n
    · exact cnt_L_102 n
    · exact absurd ((mem_S3 _).2 (by decide)) h2
    · exact absurd ((mem_S3 _).2 (by decide)) h2
    · exact cnt_L_201 n
    · exact cnt_L_202 n
    · exact absurd ((mem_S3 _).2 (by decide)) h2
    · exact absurd ((mem_S3 _).2 (by decide)) h2

theorem card_S3 : S3.card = 4 := by decide

theorem card_iso_sdiff : (isoStar 3 1 2 32 \ S3).card = 4 := by
  have h1 := card_sdiff_add_card_eq_card tunnellNeighbours_three.2.1
  have h2 := card_isoStar (p := 3) (a := 1) (b := 2) (c := 32) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [card_S3] at h1
  have h2' : ((isoStar 3 1 2 32).card : ℤ) = 8 := by rw [h2]; norm_num
  have h1' : (((isoStar 3 1 2 32 \ S3).card : ℕ) : ℤ) + 4 = ((isoStar 3 1 2 32).card : ℤ) := by exact_mod_cast h1
  omega

/-- **`T(9)` kills Tunnell's class difference**, with nothing assumed: `C(9n) + χ(−n) C(n) + 3 C(n/9) = 0` for odd `n`. -/
theorem tunnell_eigen_three {n : ℕ} (hn : n % 2 = 1) :
    (((repCount 2 32 (3 ^ 2 * n) : ℤ) - repCount' 2 (3 ^ 2 * n)) +
        quadraticChar (ZMod 3) (-(n : ZMod 3)) * ((repCount 2 32 n : ℤ) - repCount' 2 n) +
        if 3 ^ 2 ∣ n then (3 : ℤ) * ((repCount 2 32 (n / 3 ^ 2) : ℤ) - repCount' 2 (n / 3 ^ 2)) else 0) = 0 := by
  have h := tunnell_difference_at (p := 3) (by norm_num) tunnellNeighbours_three hn
  rw [card_S3, card_iso_sdiff] at h
  push_cast at h
  norm_num at h
  exact h

/-- **`GenusHeckeEigen` at `p = 3`**: the Shimura relation for Tunnell's genus at `3`, for every odd `n`, with eigenvalue
`a₃ = 3 + 1 − #E(𝔽₃) = 0` of `y² = x³ − x`. -/
theorem genusHeckeEigen_three : ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C (3 ^ 2 * n) + jacobiSym (-(n : ℤ)) 3 * C n + (if 3 ^ 2 ∣ n then (3 : ℤ) * C (n / 3 ^ 2) else 0) =
      ((3 : ℤ) + 1 - Nat.card (curveMod 3 1).toAffine.Point) * C n := by
  intro n hn
  simp only
  haveI : Fact (ringChar (ZMod 3) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; norm_num⟩
  have ht := RH.GaussianFrobenius.trace_eq_zero_of_mod_four (F := ZMod 3) (by rw [ZMod.card])
  have hc : curveMod 3 1 = shortCurve (-1 : ZMod 3) 0 := by simp [curveMod]
  have he : ((3 : ℤ) + 1 - Nat.card (curveMod 3 1).toAffine.Point) = 0 := by
    rw [hc]; unfold trace at ht; rw [ZMod.card] at ht; exact_mod_cast ht
  have hj : jacobiSym (-(n : ℤ)) 3 = quadraticChar (ZMod 3) (-(n : ZMod 3)) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; push_cast; rfl
  rw [he, zero_mul, hj]
  exact tunnell_eigen_three hn

end Three

end RH.TwoClassGenus

#print axioms RH.TwoClassGenus.nbrCount_eq_card
#print axioms RH.TwoClassGenus.count_of_cert
#print axioms RH.TwoClassGenus.tunnellNeighbours_three
#print axioms RH.TwoClassGenus.tunnell_eigen_three
#print axioms RH.TwoClassGenus.genusHeckeEigen_three
